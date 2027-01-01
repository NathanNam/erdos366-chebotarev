import IsolateNormEmbed
import IsolateHSFixed
import IsolateJoinCoord

namespace Global366.SlotEnergy.Component.Splice.Cross.Masked
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}
variable {K : Type} [Field K] [NumberField K] {x y c d : K}
open Net

open Tail Tail.Sink Tail.Sink.Exchange Tail.Sink.LiftChain Join
variable {M : ℕ} (T : Slots K M) (B : Axis T → Net.System K n)

def indexAt (q : Axis T) : Coord n (B q).S ↪ (Σ i, Coord n (B i).S) :=
  ⟨fun i => ⟨q,i⟩,by intro a b h; simpa using h⟩

structure Fit (J : ℕ) where
  a : (Σ q, Coord n (B q).S) ↪ Supply T n J
  e : ∀ q, (B q).S ↪ Move K n J
  r : Option (Move K n J) → ℕ
  unique : Function.Injective r
  ranks : ∀ q i j, (B q).r i ≤ (B q).r j ↔ r (i.map (e q)) ≤ r (j.map (e q))
  input : ∀ (g : Aut K) (u : Freq), let q := Tail.Sink.Exchange.axis T g
    Supported ((indexAt T B q).trans a) ((B q).incoming (spec T (rep q)) (g,u))
      (fun i => (fixedBatch T n J).delivered i g u.val)
  target : ∀ (g : Aut K) (u : Freq), let q := Tail.Sink.Exchange.axis T g
    Supported (e q) ((B q).dst (g,u)) (fun i => (fixedBatch T n J).displaced i g u.val)

variable {T B}
  {F : ∀ q, Coord n (B q).S → Coord n (B q).S → K}

def compactPlan (D : Fit T B J) (hd : x*d-y*c=1) (hf : ∀ q, Rows (B q) (spec T (rep q)) x y c d (F q)) :
    Short T x y n J where
  old := assemble (fun q => columns (D.e q) n) D.a F
  r := D.r
  unique := D.unique
  c := c
  d := d
  det := hd
  free g u hu k hk := by
    let q := Tail.Sink.Exchange.axis T g
    refine (D.input g ⟨u,hu⟩).independent (e:=columns (D.e q) n) ?_ hk ((hf q g ⟨u,hu⟩).1 k)
    exact fun i _ => assemble_in (S:=fun q => (B q).S) (fun q => columns (D.e q) n) D.a F ⟨q,i⟩
  grades g u hu := by
    let q := Tail.Sink.Exchange.axis T g
    have hq : mask T (rep q) g := (Tail.Sink.Exchange.axis_rep q).symm
    refine Join.transfer (D.input g ⟨u,hu⟩) ?_
      (output_support (A:=B q) (f:=(fixedBatch T n J).displaced) hq (D.target g ⟨u,hu⟩))
      (rank_preserved (D.e q) (D.ranks q)) (fun i _ => include_monomial (D.e q) g i)
      (hf q g ⟨u,hu⟩).2
    exact fun i _ => assemble_in (S:=fun q => (B q).S) (fun q => columns (D.e q) n) D.a F ⟨q,i⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Masked
open Global366.SlotEnergy.Component.Splice.Cross.Masked
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Masked.compactPlan
