import SK232Absorb
import SK228End
import SK1492End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open scoped BigOperators
open Global366.GainLink.Packet
set_option maxHeartbeats 4300000
set_option maxRecDepth 18000

variable (p : Plan d G) (sys : WindowPrice.System E) (p₀ : ℕ → ℕ)
  (pr : Finset Nat.Primes) (l : ℕ) (M M₀ : Rows d)

omit [IsGalois ℚ E] in
theorem actual1493 (hM : Function.Bijective M.mulVec)
    (h₀ : Function.Bijective M₀.mulVec)
    (h : Fin (Count d) → ℝ) (hh : ∀ i, 0 ≤ h i) :
    let r := XZ d p
    let c := debit228 d p id sys pr l
    increment r sys pr l M h =
      value228 r sys pr l M c (fun z => p.floor z.1 + h z.2) -
      value228 r sys pr l M₀ c (fun z => p.floor z.1 + (0 : Fin (Count d) → ℝ) z.2) := by
  intro r c
  have hb : sys.C.cost (prior228 r pr l + tensor228 r M (fun z => p.floor z.1)) =
      sys.C.cost (prior228 r pr l + tensor228 r M₀ (fun z => p.floor z.1)) := by
    apply sys.C_transfer.cost_congr
    intro Z
    have ht (N : Rows d) : tensor228 r N (fun z => p.floor z.1) =
        extension r N (fun _ => 0) := by
      simp only [tensor228,extension,add_zero]
      rfl
    rw [ht,ht,WindowPrice.Test.read_add,WindowPrice.Test.read_add,
      invert228 r M hM 0 Z,invert228 r M₀ h₀ 0 Z]
  rw [absorb232 r sys pr l M hM h hh]
  change value228 r sys pr l M 0 (fun z => p.floor z.1 + h z.2) -
    value228 r sys pr l M 0 (fun z => p.floor z.1) = _
  simp only [value228,Pi.zero_apply,add_zero,sub_zero,hb,sub_sub_sub_cancel_right]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.actual1493
