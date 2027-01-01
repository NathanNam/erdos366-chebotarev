import IsolateCofinal
import OrientSlots

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets _root_.Global366.Change RealLocal
open OAI.NumberTheory.Transcendence.Arith Read366 Profile366 Fontaine93 Weighted93

/-- Two sufficient uniform extension rules on the actual fixed batch. -/
def AllGrades : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (M : ℕ) (T : Slots K M)
    (n j k : ℕ), Even n → 0 < n → 0 < j → 0 < k → GradeLift T n j k

def AllMinors : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (M : ℕ) (T : Slots K M)
    (n j k : ℕ), Even n → 0 < n → 0 < j → 0 < k → MinorLift T n j k

theorem blocks (hg : AllGrades) (hm : AllMinors) (A : ℤ) : BlockAt A := by
  intro R hr ζ hz _ i j hj
  refine ⟨194,?_⟩
  intro M hM hp F ff nf gf e Z u hf he hu
  obtain ⟨T⟩ := slots_of_enlarged hp hM hf
  have hz' : Z^2+Z+1=0 := by
    apply e.injective
    change e (Z^2+Z+1) = e 0
    rw [map_add,map_add,map_pow,map_one,map_zero,he,hz]
  have hu' : u ≠ 0 := by
    apply (map_ne_zero_iff e e.injective).mp
    rw [hu]
    apply Ortho.root_nonzero (a:=A)
    rw [hr]
    exact Finset.prod_eq_zero (mem_univ i) (sub_self _)
  refine ⟨T,fun k hk => ⟨1,_,LiftChain.factor_ge k (5*Module.finrank ℚ F*j)
    (Masked.factor F j),1,?_⟩⟩
  intro n _ hn hev
  exact realizes hz' hu' e.toRingHom hev hn hj hk (hg F M T n j k hev hn hj hk)
    (hm F M T n j k hev hn hj hk)

theorem from_packet (hc : LengthComparison)
    (ha : ∀ a : ℕ, 2^60 < a → a < 2^456 → SideAt (-(a:ℤ)))
    (hg : AllGrades) (hm : AllMinors) (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_blocks hc ha (fun a _ _ => blocks hg hm (-(a:ℤ))) scan

end Census
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.blocks
#print axioms Census.from_packet
