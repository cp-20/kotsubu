import Spec.WriterPictures
import Spec.WriterScans

/-! # The obligation on the real output of a writer

The record comes from the calls that produced the file. It contains
tables, tokens in order, and any header bits written between them. The
checks use the actual decoder, with no caller-supplied table choices,
extra-bit rules, starting states, or final bit counts. -/

namespace Kotsubu.Spec.Writer

inductive Record where
  | deflate (blocks : List Block)
  | webp (kind : PictureKind) (images : List Image)
  | jpeg (scans : List Scan)

def Record.check (file : File) : Record → Read Unit
  | .deflate blocks => checkBlocks blocks file
  | .webp kind images => checkImages kind images file
  | .jpeg scans => checkScans scans file

/-- A successful call has these input records and these bytes of output.
    The relation is to be supplied by the implementation. It must retain
    the actual arguments, including the table, count and starting position.
    An attempt that ran out of room must not be returned as a success. -/
def FromHeaders (success : Record → File → Prop) : Prop :=
  ∀ record file, success record file → record.check file = .ok ()

end Kotsubu.Spec.Writer
