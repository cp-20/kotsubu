import Spec.WriterCopies
import Spec.WriterOutputExamples

/-! # A source different from the correctly decoded file must still fail -/

namespace Kotsubu.Spec.Writer.CopyExamples

open OutputExamples

def done := code 0 256
def repeatFour := [code 0 65, code 0 257, code 1 0, done]
def threeMore := fixed [code 0 257, code 1 0, done]
def firstByte := Block.stored (plainBlock 0 false [65])

#guard describes ⟨#[65]⟩ [fixed letter]
#guard !describes ⟨#[66]⟩ [fixed letter]
#guard !describes ⟨#[65, 65]⟩ [fixed letter]
#guard describes ⟨#[65, 65, 65, 65]⟩ [fixed repeatFour]
#guard !describes ⟨#[65, 65, 66, 65]⟩ [fixed repeatFour]
#guard !describes ⟨#[65, 65, 65]⟩ [fixed repeatFour]
#guard describes ⟨#[65, 65, 65, 65]⟩ [firstByte, threeMore]
#guard !describes ⟨#[66, 66, 66, 66]⟩ [firstByte, threeMore]
#guard !describes ⟨#[65, 65, 65]⟩ [threeMore]
#guard !describes ⟨#[65]⟩ [firstByte] -- BFINAL is clear in this stored block.
#guard !describes ⟨#[]⟩ []
#guard describes ⟨#[]⟩ [.stored (plainBlock 0 true [])]

-- Deflate section 3.2.3, with an overlap of three bytes.
def xy : List UInt8 := [88, 89, 88, 89, 88, 89, 88]
#guard copies xy 2 [code 0 259, code 1 1, done] == some 7
#guard copies xy 2 [code 0 259, code 1 0, done] == none
#guard copies xy 2 [code 0 259, code 1 2, done] == none
#guard copies xy 2 [code 0 259, code 1 1] == none
#guard copies xy 2 [code 0 259, code 1 1, done, done] == none
#guard copies (List.replicate 13 0) 1 [code 0 265 1 1, code 1 0, done] == some 13
#guard copies (List.replicate 13 0) 1 [code 0 265 0 1, code 1 0, done] == none
#guard copies (List.replicate 13 0) 1 [code 0 265 1 2, code 1 0, done] == none
#guard copies (List.replicate 259 0) 1 [code 0 285, code 1 0, done] == some 259
#guard copies (List.replicate 259 0) 1 [code 0 284 5 31, code 1 0, done] == none

def zlibLetter : File := ⟨#[120, 94, 115, 4, 0, 0, 66, 0, 66]⟩

#guard (inflate zlibLetter 0 true).toOption.any fun (data, stop) => data.data = #[65] && stop = zlibLetter.size
#guard (inflate ⟨#[120, 94, 115, 4, 0, 0, 67, 0, 66]⟩ 0 true).toOption.isNone
#guard (inflate (zlibLetter.push 0) 0 true).toOption.any fun (_, stop) => stop ≠ (zlibLetter.push 0).size

end Kotsubu.Spec.Writer.CopyExamples
