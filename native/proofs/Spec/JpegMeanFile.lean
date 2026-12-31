import Spec.JpegMeanRows

/-! # From row observations to a whole progressive DC scan

Start all predictors at zero. Check the size in bytes, recover
the exact list of logical inputs, and read every square using
the order from the scan. The final vector of a row can contain
any number of unused lanes. They are absent from the file. -/

namespace Kotsubu.Spec.Jpeg.MeanFile
open WalkFollowed SequentialPredict SequentialOrder SequentialStrip MeanList MeanBytes

def initial : SequentialPredict.State := fun _ => 0

def indexed (s : HeaderNames.Scan) (bs : List Block) (n : Nat) (tail : List UInt8) :=
  let inputs := stream initial bs
  let raw := bs.flatMap Block.raw
  raw.length = n ∧ (packed bs).length = n * 2 ∧ inputs.length = n ∧
    PhysicalInverse.recover s (packed bs) tail = inputs.map some ∧
    ∀ i x, raw[i]? = some x → PhysicalWords.atWord s inputs i x

variable {s : HeaderNames.Scan} {bs : List Block} {r : Source} {per w h : Nat}

theorem length (sent : MeanBytes.Sent s initial bs) :
    (packed bs).length = bs.length * 2 := by
  have same := (emitted sent.mode sent.old sent.seen).1
  have num := (directory sent []).2.1
  rw [packed, ← same, ← sent.mode, ACFinish.bytes, PhysicalSlot.length, num, sent.mode]
  rfl

theorem all (sent : MeanBytes.Sent s initial bs) (tail : List UInt8) :
    indexed s bs bs.length tail := by
  obtain ⟨exactList, num, words⟩ := directory sent tail
  exact ⟨(emitted sent.mode sent.old sent.seen).2, length sent, num, exactList, words⟩

attribute [local irreducible] indexed MeanScan.reads

theorem color (mode : s.mode = 0) (size : per = 1 ∨ per = 2)
    (seen : MeanRows.colored initial r per w h)
    (header : SquareBytes.Tables s (stream initial (MeanRows.color r per w h)))
    (out : Writer.Buffer) (ok : out.held.Clean ∧ out.held.size < 8)
    (tail : List UInt8) (back : List Bool) :
    let data := MeanRows.color r per w h
    indexed s data (w * h * (per * per + 2)) tail ∧
    MeanScan.reads s initial data r per w (interleaved (parts s per) w h).flatten out tail back := by
  have sent : MeanBytes.Sent s initial (MeanRows.color r per w h) :=
    ⟨mode, SequentialPredict.zero, MeanRows.checkColor size seen, header⟩
  have exactSize := all sent tail
  rw [MeanRows.enough] at exactSize
  exact ⟨exactSize, MeanScan.color size sent out ok tail back⟩

theorem gray (mode : s.mode = 0) (seen : MeanRows.plain initial r w h)
    (header : SquareBytes.Tables s (stream initial (SequentialFile.plain r w h)))
    (out : Writer.Buffer) (ok : out.held.Clean ∧ out.held.size < 8)
    (tail : List UInt8) (back : List Bool) :
    let data := SequentialFile.plain r w h
    indexed s data (w * h) tail ∧
    MeanScan.reads s initial data r 1 w (Jpeg.alone w h).flatten out tail back := by
  have sent : MeanBytes.Sent s initial (SequentialFile.plain r w h) :=
    ⟨mode, SequentialPredict.zero, MeanRows.checkGray seen, header⟩
  have exactSize := all sent tail
  rw [MeanRows.count] at exactSize
  exact ⟨exactSize, MeanScan.gray sent out ok tail back⟩
/-- info: 'Kotsubu.Spec.Jpeg.MeanFile.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms length

/-- info: 'Kotsubu.Spec.Jpeg.MeanFile.all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms all

/-- info: 'Kotsubu.Spec.Jpeg.MeanFile.color' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms color

/-- info: 'Kotsubu.Spec.Jpeg.MeanFile.gray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gray

end Kotsubu.Spec.Jpeg.MeanFile
