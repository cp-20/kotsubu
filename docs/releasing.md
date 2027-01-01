# Release checklist

1. Update the version in `package.json` and `package-lock.json`, then write
   the release notes in [CHANGELOG.md](../CHANGELOG.md).
2. Rebuild from a clean source tree and run the [full checks](../CONTRIBUTING.md).
   The workflow that publishes runs all tests again. The proofs don't have to pass:
   check that [the page about them](correctness.md#which-code-the-proofs-are-about)
   names the version that they are about, and the functions that changed since.
   For codec changes, and also for other options of the compiler, compare the new build with the
   published package [in workerd](../bench/README.md#did-a-build-get-slower). Node.js alone doesn't
   show if Workers get slower. Then collect a new benchmark and review any regressions.
   Check both entry points, the release report, third-party notices and the
   HEIC source archives.
   **Judge the results for all public pictures with the last commit, too, next to those of the last release**: is each one within
   [the limits for losses](correctness.md#a-correct-result)? No picture may be beyond them only now, unless there is a reason that is written
   down there. Random pictures in the tests are small, and don't use what is only for large ones. That's why colors in some JPEG
   files were blurred from 0.4.1 to 0.11.0. The tool isn't in this repository. It judges as
   [judge.mjs](../native/test/readers/judge.mjs) does, with 360 and 1000 pixels at Q80 and Q90, and takes an hour on ten machines.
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

## The Go package

`go get` takes the files of a tag from this repository, so the modules of the Go package have to
be in git: `go/raster.wasm` and `go/avif.wasm`, 1.9 MB, or about 0.68 MB compressed. Each version of them stays in the history forever. So they
only change for a release:

1. After `npm run build`, run `bash scripts/build-go.sh`. It writes both modules, their notices
   and the license. Commit them together with the version of the release.
2. The workflow in `ci.yml` always builds the modules from the sources and tests the Go
   package with those. For a tag, it also requires that those in git are the same.
3. A module in a folder has tags with the name of that folder: `go/v0.5.0` for version 0.5.0. Both
   packages have the same version. The tag has to be on the commit that `v0.5.0` is on. Only `go/v0.4.0` is on a later one
   than `v0.4.0`, because the Go package came after that release. Nothing else publishes
   the Go package: the first `go get` of a version makes the proxy of Go keep it, and it can't change after that.

A job in `release.yml` could make that tag, after the one that publishes to npm. There is none yet:

```yaml
  go:
    needs: verify
    runs-on: ubuntu-24.04
    permissions:
      contents: write
    steps:
      - name: Tag the Go package
        env:
          GH_TOKEN: ${{ github.token }}
        run: gh api "repos/$GITHUB_REPOSITORY/git/refs" -f "ref=refs/tags/go/$GITHUB_REF_NAME" -f "sha=$GITHUB_SHA"
      - name: Ask the proxy for it, so that pkg.go.dev finds it
        run: curl -sSf --retry 5 "https://proxy.golang.org/github.com/cp-20/kotsubu/go/@v/$GITHUB_REF_NAME.info"
```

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

The website is under `docs/`: a front page, and two self-contained pages with all numbers.
GitHub Pages serves it from `main`. The front page runs the published package from jsDelivr,
so push `main` after the release is on npm. To refresh it, follow the reference
update instructions in the [benchmark guide](../bench/README.md).
Check the hosted page before announcing a release.
