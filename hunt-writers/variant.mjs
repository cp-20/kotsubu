import {readFileSync, writeFileSync} from 'node:fs';
import assert from 'node:assert/strict';
const part=Number(process.env.PART);
if (part===1) process.exit(0);
const pad=part===3?4:2,energy=[0,0,8,32][part-1];
const margin=String.raw`
static Rect
around(Rect r, int w, int h)
{
	const int x = r.x >= PADDING ? r.x - PADDING : 0;
	const int y = r.y >= PADDING ? r.y - PADDING : 0;
	const int right = (r.x + r.w + PADDING + 1) & ~1;
	const int bottom = (r.y + r.h + PADDING + 1) & ~1;
	return (Rect) { x, y, (right < w ? right : w) - x, (bottom < h ? bottom : h) - y };
}

`.replaceAll('PADDING',pad);
const webp='native/webp.c',lossless='native/vp8l-any.c';
const source=readFileSync(webp,'utf8');
let trial=source.replace('\nint\nmovie_add(',margin+'int\nmovie_add(')
    .replace('\t\tpick_pixels(m, img, marks, &p);','\t\tif (m->frames && !m->config.lossless)\n\t\t\tp.q.rect = around(p.q.rect, m->width, m->height);\n\t\tpick_pixels(m, img, marks, &p);')
    .replace('\t\tpick_planes(m, img, planes, marks, &p);','\t\tif (m->frames)\n\t\t\tp.q.rect = around(p.q.rect, w, h);\n\t\tpick_planes(m, img, planes, marks, &p);');
if(part===4)trial=trial.replace('else if (!first && marks && m->hides)','else if (0 && !first && marks && m->hides)').replace('if (m->hides && m->frames && unseen_marks','if (0 && m->hides && m->frames && unseen_marks');
assert.equal(trial.split('around(p.q.rect').length,3);
writeFileSync(webp,trial);
const original=readFileSync(lossless,'utf8');
const updated=original.replace('t[i].group = t[i].flat < 24;','t[i].group = t[i].flat < 24 && t[i].energy > '+energy+';');
assert.notEqual(original,updated);
writeFileSync(lossless,updated);
