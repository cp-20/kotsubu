// spent OUT COMMAND...: runs a command, and writes the CPU time of all its threads, the time on the clock (both in ms), and its largest memory (KB) to OUT
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
int main(int n, char **a) {
	struct timespec s, e; struct rusage u; int status; if (n < 3) return 2;
	clock_gettime(CLOCK_MONOTONIC, &s); pid_t p = vfork();
	if (!p) { execvp(a[2], a + 2); _exit(127); }
	wait4(p, &status, 0, &u); clock_gettime(CLOCK_MONOTONIC, &e);
	FILE *f = fopen(a[1], "w"); if (!f) return 3;
	fprintf(f, "[%.3f,%.3f,%ld]", (u.ru_utime.tv_sec + u.ru_stime.tv_sec) * 1e3 + (u.ru_utime.tv_usec + u.ru_stime.tv_usec) / 1e3, (e.tv_sec - s.tv_sec) * 1e3 + (e.tv_nsec - s.tv_nsec) / 1e6, u.ru_maxrss); fclose(f);
	return WIFEXITED(status) ? WEXITSTATUS(status) : 128 + WTERMSIG(status);
}
