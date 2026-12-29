# Release checklist

1. Update the version in `package.json` and `package-lock.json`, then write
   the release notes in [CHANGELOG.md](../CHANGELOG.md).
2. Rebuild from a clean source tree and run the [full checks](../CONTRIBUTING.md).
   The workflow that publishes runs all tests again. The proofs don't have to pass:
   check that [the page about them](correctness.md#which-code-the-proofs-are-about)
   names the version that they are about, and the functions that changed since.
   For codec changes, collect a new benchmark and review any regressions.
   Check both entry points, the release report, third-party notices and the
   HEIC source archives.
3. Run `npm pack --dry-run` and inspect the allowlisted files. Review the
   tarball and its integrity before publishing. The prepack hook checks
   the native build manifest, file permissions and byte-for-byte agreement
   with `dist/`. Use the published tarball for GitHub Releases so both
   channels have the same archive checksum.
4. Tag the tested commit with `v` followed by the exact package version.
   Select that tag when starting the **Publish to npm** workflow. For
   example, run `gh workflow run release.yml --ref v0.1.0` for that tag.
   The job refuses branch refs and mismatched tags.
5. Check `npm view kotsubu@VERSION dist.integrity`, install that version in
   a fresh directory and run both the Node.js and Worker examples. Link the
   release notes, tarball, checksums and offline benchmark in the GitHub
   release.

## Registry authentication

The initial publication needs an authorized npm maintainer. Subsequent
releases can use [npm trusted publishing](https://docs.npmjs.com/trusted-publishers/).
Configure a GitHub Actions trusted publisher on the npm package for owner
`cp-20`, repository `kotsubu` and workflow `release.yml`. Under **Allowed
actions**, grant `npm publish` for this workflow. It does not need
`npm dist-tag` access. The registry must have this configuration before
the release job can authenticate.

The publication workflow builds and tests the archive in a read-only job.
Only the publish job has permission to request an OIDC token. It downloads
the artifact from that run, checks the SHA-256 manifest and publishes the
tarball with provenance. No long-lived npm token is required in the
repository. Normal pushes and pull requests cannot publish a package.

After npm accepts the upload, a separate read-only job waits for the exact
version and the `latest` tag. It checks SHA-512 and downloads the published
archive for a byte comparison. A temporary `0.0.0-stage` entry can be visible
while a new package is processing. If verification times out, recheck the
registry with `node scripts/verify-published.mjs` and the tested archive in
`artifacts/`. Do not repeat the upload just because the registry is slow.

## Documentation

The report is a self-contained page under `docs/`. GitHub Pages can serve
it directly from `main` and `/docs`. To refresh it, follow the reference
update instructions in the [benchmark guide](../bench/README.md).
Check the hosted page before announcing a release.
