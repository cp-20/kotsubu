/* What the hosts in C share: the list of conversions, the times and the result file, which is that of engine.mjs */
#pragma once
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct { uint8_t *data; size_t size; } Bytes;
typedef struct {
	char name[128];
	Bytes input;
	bool svg;
	uint32_t rest[4];              /* width, height, quality, format */
	uint32_t status, width, height, frames;
	size_t size;
	uint64_t hash;
	double first, *times;
} Job;
typedef struct { uint32_t status, width, height, frames; Bytes data; } Picture;

/* Each host has these. */
typedef struct Host Host;
static uint8_t *memory_of(Host *h, size_t *size);
static uint32_t call(Host *h, int function, int n, const uint32_t *values);
enum { MALLOC, PROXY_CONVERT, SVG_CONVERT, FREE_OUTPUT, INITIALIZE, FUNCTIONS };
static const char *const names[FUNCTIONS] = { "malloc", "proxy_convert", "svg_convert", "free_output", "_initialize" };

static void
fail(const char *why)
{
	fprintf(stderr, "%s\n", why);
	exit(1);
}

static double
now(void)
{
	struct timespec t;
	clock_gettime(CLOCK_MONOTONIC, &t);
	return t.tv_sec * 1e3 + t.tv_nsec / 1e6;
}

static Bytes
read_file(const char *path)
{
	FILE *const f = fopen(path, "rb");
	if (!f)
		fail(path);
	fseek(f, 0, SEEK_END);
	Bytes b = { .size = ftell(f) };
	rewind(f);
	b.data = malloc(b.size + 1);
	if (fread(b.data, 1, b.size, f) != b.size)
		fail(path);
	fclose(f);
	return b;
}

static uint32_t
word(Host *h, uint32_t at)
{
	size_t size;
	const uint8_t *const m = memory_of(h, &size);
	uint32_t n;
	if (at > size - 4)
		fail("outside of the memory");
	memcpy(&n, m + at, 4);
	return n;
}

/* Everything that src/engine/core.mjs does for a conversion */
static Picture
convert(Host *h, const Job *j)
{
	const uint32_t n = j->input.size, at = call(h, MALLOC, 1, &n);
	if (!at)
		return (Picture) { .status = 413 };
	size_t size;
	uint8_t *m = memory_of(h, &size);
	if (at > size || n > size - at)
		fail("outside of the memory");
	memcpy(m + at, j->input.data, n);
	/* The module frees the input. */
	const uint32_t *const o = j->rest;
	const uint32_t r = j->svg ? call(h, SVG_CONVERT, 7, (uint32_t[]) { at, n, o[0], o[1], o[2], o[3], 1 }) :
		call(h, PROXY_CONVERT, 11, (uint32_t[]) { at, n, o[0], o[1], o[2], o[3], 0, 0, 1, 0, 0 });
	Picture p = { word(h, r), word(h, r + 4), word(h, r + 8), word(h, r + 20) };
	if (!p.status) {
		const uint32_t all = word(h, r + 36);
		p.data.data = malloc(all + 1);
		for (uint32_t piece = word(h, r + 28); piece; piece = word(h, piece)) {
			const uint32_t start = word(h, piece + 4), length = word(h, piece + 8);
			m = memory_of(h, &size);
			if (start > size || length > size - start || length > all - p.data.size)
				fail("outside of the memory");
			memcpy(p.data.data + p.data.size, m + start, length);
			p.data.size += length;
		}
	}
	call(h, FREE_OUTPUT, 0, NULL);
	return p;
}

/* FNV-1a. engine.mjs writes it, too. */
static uint64_t
hash_of(Bytes b)
{
	uint64_t h = 0xcbf29ce484222325;
	for (size_t i = 0; i < b.size; i++)
		h = (h ^ b.data[i]) * 0x100000001b3;
	return h;
}

static int
by_size(const void *a, const void *b)
{
	const double x = *(const double *) a, y = *(const double *) b;
	return (x > y) - (x < y);
}

static Job *
read_jobs(const char *path, int *count, double *input)
{
	char line[4096];
	FILE *const f = fopen(path, "r");
	Job *jobs = NULL;
	if (!f)
		fail(path);
	*count = 0, *input = 0;
	while (fgets(line, sizeof(line), f)) {
		char file[3000];
		int svg;
		jobs = realloc(jobs, (*count + 1) * sizeof(Job));
		Job *const j = &jobs[(*count)++];
		*j = (Job) { 0 };
		if (sscanf(line, "%127[^\t]\t%2999[^\t]\t%d\t%u\t%u\t%u\t%u", j->name, file, &svg, &j->rest[0], &j->rest[1], &j->rest[2], &j->rest[3]) != 7)
			fail(line);
		j->svg = svg;
		j->input = read_file(file);
		*input += j->input.size;
	}
	fclose(f);
	return jobs;
}

static void fresh(Host *h);

/* All rounds, and the file with the results */
static void
measure(Host *h, char **args, const char *runtime, double compile, double cached, double instance)
{
	const int rounds = atoi(args[3]), skipped = atoi(args[4]);
	int count, instances = 1;
	double input;
	Job *const jobs = read_jobs(args[2], &count, &input);
	for (int i = 0; i < count; i++)
		jobs[i].times = calloc(rounds, sizeof(double));
	for (int round = 0; round < rounds; round++)
		for (int i = 0; i < count; i++) {
			Job *const j = &jobs[i];
			if (j->status)
				continue;
			const double start = now();
			const Picture p = convert(h, j);
			const double ms = now() - start;
			if (!round)
				j->status = p.status, j->width = p.width, j->height = p.height, j->frames = p.frames, j->size = p.data.size, j->hash = hash_of(p.data), j->first = ms;
			free(p.data.data);
			if (round >= skipped)
				j->times[round - skipped] = ms;
			/* As in the package, nobody uses an instance again after it has run out of memory. The later rounds leave this picture out. */
			if (p.status)
				fresh(h), instances++;
		}
	double high = 0;
	char line[256];
	FILE *f = fopen("/proc/self/status", "r");
	while (fgets(line, sizeof(line), f))
		if (sscanf(line, "VmHWM: %lf", &high) == 1)
			break;
	fclose(f);
	size_t size;
	memory_of(h, &size);
	f = fopen(args[5], "w");
	fprintf(f, "{\"runtime\":\"%s\",\"module\":\"%s\",\"compile\":%f,\"cached\":%f,\"instance\":%f,\"instances\":%d,\"memory\":%f,\"high\":%f,\"input\":%f,\"jobs\":[",
		runtime, args[1], compile, cached, instance, instances, size / 1048576., high / 1024, input / 1048576);
	for (int i = 0; i < count; i++) {
		Job *const j = &jobs[i];
		const int n = rounds - skipped;
		qsort(j->times, n, sizeof(double), by_size);
		fprintf(f, "%s{\"name\":\"%s\",\"status\":%u,\"width\":%u,\"height\":%u,\"frames\":%u,\"size\":%zu,\"hash\":\"%016llx\",\"first\":%f,\"ms\":%f,\"least\":%f}",
			i ? "," : "", j->name, j->status, j->width, j->height, j->frames, j->size, (unsigned long long) j->hash, j->first, j->times[n / 2], j->times[0]);
	}
	fprintf(f, "]}\n");
	fclose(f);
	printf("%s: compile %.0f ms, cached %.1f ms, instance %.2f ms\n", runtime, compile, cached, instance);
}
