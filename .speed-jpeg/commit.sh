git add native docs CHANGELOG.md; git -c user.email="$(git log -1 --format=%ae main)" commit -q "$@"; git log -1 --format='%h %ae %s'
