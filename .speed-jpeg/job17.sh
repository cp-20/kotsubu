case $PART in
1) bash .speed-jpeg/job16.sh ;;
2) bash scripts/one-cpu.sh bash native/test/simd.sh ;;
3) PART=1 bash .speed-jpeg/job15.sh ;;
*) bash .speed-jpeg/job15.sh ;;
esac
