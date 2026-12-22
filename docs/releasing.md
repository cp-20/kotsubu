# Release checklist

1. Update the version in `package.json` and `package-lock.json`, then write
   the release notes in [CHANGELOG.md](../CHANGELOG.md).
2. Rebuild from a clean source tree and run the [full checks](../CONTRIBUTING.md).
   For codec changes, collect a new benchmark and review any regressions.
   Check both entry points, the release report, third-party notices and the
   HEIC source archives.
3. Run `npm pack --dry-run` and inspect the allowlisted files. Review the
   tarball and its integrity before publishing. The prepack hook checks
   the native build manifest and byte-for-byte agreement with `dist/`.
4. Tag the tested commit with `v` followed by the exact package version.
   Select that tag when starting the **Publish to npm** workflow. The job
   refuses branch refs and mismatched tags.
5. Check `npm view kotsubu@VERSION dist.integrity`, install that version in
   a fresh directory and run both the Node.js and Worker examples. Link the
   release notes, tarball, checksums and offline benchmark in the GitHub
   release.

## Registry authentication

The initial publication needs an authorized npm maintainer. Subsequent
releases can use [npm trusted publishing](https://docs.npmjs.com/trusted-publishers/).
Configure a GitHub Actions trusted publisher on the npm package for owner
`cp-20`, repository `kotsubu` and workflow `release.yml`. This is a registry
setting. Adding the workflow file alone does not create the trust relationship.

The publication workflow builds and tests the archive in a read-only job.
Only the final job has permission to request an OIDC token. It downloads
the artifact from that run, checks the SHA-256 manifest and publishes the
tarball with provenance. No long-lived npm token is required in the
repository. Normal pushes and pull requests cannot publish a package.

## Documentation

The report is a self-contained page under `docs/`. GitHub Pages can serve
it directly from `main` and `/docs`. To refresh it, follow the reference
update instructions in the [benchmark guide](../bench/README.md).
Check both the hosted page and the offline copy before announcing a release.
