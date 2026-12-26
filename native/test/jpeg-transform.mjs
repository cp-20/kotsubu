// How far can the levels of jpeg-writer.c be from the exact ones? This follows the transform with a
// formula for each number instead of a value: how much each of the 64 samples and each rounding
// before it adds. So the result is true for all blocks of samples.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'

const source = readFileSync(new URL('../jpeg-writer.c', import.meta.url), 'utf8')
const constant = name => Number(new RegExp(`\\b${name} = (\\d+)`).exec(source)[1])
const list = name => new RegExp(`\\b${name}\\b[^=;]*= \\{([^;]*)\\};`).exec(source)[1].match(/[\d.]+/g).map(Number)
const [tangent1, tangent2, tangent3, ratio] = ['TANGENT_1', 'TANGENT_2', 'TANGENT_3', 'RATIO'].map(constant)
const [wave1, wave3, wave5, wave7] = ['WAVE_1', 'WAVE_3', 'WAVE_5', 'WAVE_7'].map(constant)
const across = list('ACROSS'), down = list('DOWN'), tables = list('TABLES')

const ROUNDINGS = 2000
let roundings = 0, largest = 0
const sum = (a, f) => a.reduce((s, x) => s + f(x), 0)

/** samples and errors: how often each one is in this number. Each error is at most half a unit.
 *  The number is always a multiple of 2 ** unit. */
class Value {
	constructor(samples, errors, unit) {
		Object.assign(this, { samples, errors, unit })
		const error = sum(errors, Math.abs) / 2
		const high = sum(samples, x => Math.max(127 * x, -128 * x)) + error, low = sum(samples, x => Math.min(127 * x, -128 * x)) - error
		largest = Math.max(largest, high, -low - 1)
		assert(largest < 32767.5, 'a number has more than 16 bits')
	}
	with(other, sign) {
		return new Value(this.samples.map((x, i) => x + sign * other.samples[i]), this.errors.map((x, i) => x + sign * other.errors[i]), Math.min(this.unit, other.unit))
	}
	plus(other) { return this.with(other, 1) }
	minus(other) { return this.with(other, -1) }
	shifted(n) { return new Value(this.samples.map(x => x * 2 ** n), this.errors.map(x => x * 2 ** n), this.unit + n) }
	times(factor) {
		const errors = this.errors.map(x => x * factor / 32768)
		let unit = this.unit - 15
		for (let odd = factor; odd % 2 === 0; odd /= 2) unit++
		if (unit < 0) {
			assert(roundings < ROUNDINGS)
			errors[roundings++] = 1
			unit = 0
		}
		return new Value(this.samples.map(x => x * factor / 32768), errors, unit)
	}
}

// transform_down() and transform_across(), in the same order
function transformDown(x) {
	const s = [0, 1, 2, 3].map(i => x[i].plus(x[7 - i])), d = [0, 1, 2, 3].map(i => x[i].minus(x[7 - i]).shifted(5))
	const a0 = s[0].plus(s[3]), a1 = s[1].plus(s[2]), t0 = s[0].minus(s[3]).shifted(4), t1 = s[1].minus(s[2]).shifted(4)
	const a = d[0].minus(d[3].times(tangent3)).times(ratio), b = d[3].plus(d[0].times(tangent3)).times(ratio)
	const e = d[2].plus(d[1].times(tangent1)), f = d[1].minus(d[2].times(tangent1)), p = a.plus(e), r = b.plus(f)
	return [a0.plus(a1).shifted(4), p.plus(r).times(16384), t0.plus(t1.times(tangent2)), a.minus(e).times(24576),
		a0.minus(a1).shifted(4), b.minus(f).times(24576), t0.times(tangent2).minus(t1), p.minus(r).times(16384)]
}
function transformAcross(x) {
	const s = [0, 1, 2, 3].map(i => x[i].plus(x[7 - i]).times(8192)), d = [0, 1, 2, 3].map(i => x[i].minus(x[7 - i]))
	const a0 = s[0].plus(s[3]), a1 = s[1].plus(s[2]), t0 = s[0].minus(s[3]), t1 = s[1].minus(s[2])
	return [a0.plus(a1), d[1].times(wave3).plus(d[0].times(wave1)).plus(d[2].times(wave5)).plus(d[3].times(wave7)),
		t0.plus(t1.times(tangent2)), d[0].times(wave3).minus(d[2].times(wave1)).minus(d[3].times(wave5)).minus(d[1].times(wave7)),
		a0.minus(a1), d[3].times(wave3).minus(d[1].times(wave1)).plus(d[0].times(wave5)).plus(d[2].times(wave7)),
		t0.times(tangent2).minus(t1), d[2].times(wave3).minus(d[3].times(wave1)).minus(d[1].times(wave5)).plus(d[0].times(wave7))]
}

const EIGHT = [0, 1, 2, 3, 4, 5, 6, 7]
const wave = (k, i) => k ? Math.cos((2 * i + 1) * k * Math.PI / 16) / 2 : Math.sqrt(1 / 8)
const none = new Array(ROUNDINGS).fill(0)
const columns = EIGHT.map(x => transformDown(EIGHT.map(y => new Value(EIGHT.flatMap(i => EIGHT.map(j => i === y && j === x ? 1 : 0)), none, 0))))
// A block with an edge is the sum of two: push_behind() adds one with values from -120 to 120, eight times as large as they
// should be, and divides its strengths by 8 with one more rounding. All others have only the first part.
let worst = 0, place = '', worstPushed = 0
for (const v of EIGHT) {
	const row = transformAcross(columns.map(column => column[v]))
	for (const u of EIGHT) {
		const scale = across[u] * down[v], exact = EIGHT.flatMap(y => EIGHT.map(x => wave(v, y) * wave(u, x)))
		const error = 128 * sum(row[u].samples.map((x, i) => x / scale - exact[i]), Math.abs) + sum(row[u].errors, Math.abs) / 2 / scale
		const most = 128 * sum(exact, Math.abs)
		for (let step = 1; step < 256; step++) {
			// prepare_division()
			const whole = scale * step, more = Math.min(Math.floor(Math.log2(32767.5 / 32768 * whole)), 14), factor = Math.round(32768 * 2 ** more / whole)
			assert(factor < 32768 && more >= 1)
			// Of the two roundings, the last one is that of the level.
			const all = error + step / 2 ** more / 2 + most * Math.abs(factor * whole / 2 ** (15 + more) - 1)
			const pushed = all + error / 8 + 1 / scale / 2 + most / 8 * Math.abs(factor * whole / 2 ** (15 + more) - 1)
			worstPushed = Math.max(worstPushed, pushed)
			if (all > worst) [worst, place] = [all, `step ${step} of wave ${u} across and ${v} down`]
		}
	}
}
assert(tables.length === 256 && worst < 0.3 && worstPushed < 0.3, `a strength is up to half a step + ${worst} from its level, and at edges ${worstPushed}`)
console.log(`Strengths in JPEG files are up to half a step + ${worst.toFixed(4)} from the level (${place}). At edges, it's ${worstPushed.toFixed(4)}. The largest number is ${Math.ceil(largest)}.`)
