import SK228End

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


open WindowPrice
variable {C D : Type} [Fintype C] [Fintype D]

omit [IsGalois ℚ E] in
/-- At nonnegative increments the transformed observations supply the
starting taps. The two tensor prices use the same output basis even
if the starting depth varies between primed positions. -/
theorem absorb232 (r : Readings E C G) (sys : WindowPrice.System E)
    (pr : Finset Nat.Primes) (l : ℕ) (M : Matrix D C (𝓞 E))
    (hM : Function.Bijective M.mulVec) (h : D → ℝ) (hh : ∀ j, 0 ≤ h j) :
    increment r sys pr l M h =
      value228 r sys pr l M 0 (fun z => r.floor z.1 + h z.2) -
      value228 r sys pr l M 0 (fun z => r.floor z.1) := by
  have h0 : ground r = extension r (1 : Matrix C C (𝓞 E)) (fun _ => 0) := by
    have hid (i : C) : (1 : Matrix C C (𝓞 E)) i =
        (fun j => if i = j then 1 else 0) := by
      funext j
      exact Matrix.one_apply
    simp only [ground,extension,hid,add_zero]
  have hr (Z : ScaledModel sys.v₀ 0) :
      (base r pr l).read Z =
        (prior228 r pr l + extension r M (fun _ => 0)).read Z := by
    change (prior228 r pr l + ground r).read Z = _
    rw [h0,Test.read_add,Test.read_add,invert228 r M hM 0 Z]
  have hb := sys.C_transfer.cost_congr hr
  have he : sys.C.cost (base r pr l + extension r M h) =
      sys.C.cost (prior228 r pr l + extension r M h) := by
    refine Eq.trans ?_ (shiftAbsorb187 r sys M (fun _ => 0) h hh (prior228 r pr l))
    apply sys.C_transfer.cost_congr
    intro Z
    rw [Test.read_add,Test.read_add,hr Z]
  have ht : tensor228 r M (fun z => r.floor z.1) = extension r M (fun _ => 0) := by
    simp only [tensor228,extension,add_zero]
  rw [increment,he,hb,sub_div,value228,value228,tensorExtension228,ht,sub_zero,sub_zero]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.absorb232
