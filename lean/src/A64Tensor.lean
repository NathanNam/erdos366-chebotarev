import A64Project
import A64Detect
import A64Restrict

namespace Erdos366.Action
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 255000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets
variable {E : Type} [Field E] [NumberField E] {n l m j k : ℕ} {b : Set ℝ}
variable {Z} (B : Frame Z (l+1) m b)
variable {s t : ℤ} {g h : Fontaine.Branch v.resPrime E}
variable {u d : Tilt v.resPrime}

def action (Z : ScaledModel v κ) (E : Type) [Field E] [NumberField E] (n m : ℕ) :
    Coeff Z.U ((prism v.resPrime).R E) (fun j => Over E (T Z n j)) :=
  chooseRep ((extend (ordinary Z n m) E).comp (wrap E (prism v.resPrime).A).toRingHom)

theorem left_action (Z : ScaledModel v κ) (E : Type) [Field E] [NumberField E] (n m : ℕ)
    (z : Tilt v.resPrime) :
    ∀ᶠ i in Z.U, (action Z E n m).rep (cutoff v.resPrime ((prism v.resPrime).R E) z) i =
      Over.l (coeff Z n m z i) := by
  apply GermRing.eq.mp
  unfold action cutoff
  rw [represents]
  refine (congrArg (extend (ordinary Z n m) E)
    (wrap_left E (prism v.resPrime).A (L62.bracket _ z))).trans ?_
  rw [extend_left,on_bracket,GermRing.map_mk]

theorem integer_action (Z : ScaledModel v κ) (E : Type) [Field E] [NumberField E] (n m : ℕ)
    (y : 𝓞 E) :
    ∀ᶠ i in Z.U, (action Z E n m).rep (Algebra.TensorProduct.includeRight (R := ℤ) y) i =
      overLit Z E n i (modO (p^n) y) := by
  have he : ∀ᶠ i in Z.U, (action Z E n m).rep
      (Algebra.TensorProduct.includeRight (R := ℤ) y) i = Over.r y := by
    apply GermRing.eq.mp
    unfold action
    rw [represents]
    exact (congrArg (extend (ordinary Z n m) E)
      (wrap_right E (prism v.resPrime).A y)).trans (extend_right _ _ _)
  filter_upwards [he] with i hi
  exact hi.trans (Over.literal_modO (t_cast Z n i) y).symm

theorem tensor_ann (E : Type) [Field E] [NumberField E] (I : Sector) (hb : 0 < width b)
    (hx : nu v.resPrime u ∈ Icc 0 (ceiling v.resPrime (l+1) m)) (hu : u ≠ 0) :
    ann (action Z E (l+1) m) (multi Z E (block B I hx)) = floorIdeal E u (l+1) := by
  unfold action
  rw [restrict_ann,ann_tensor,faithful B I hb hx hu,change_span,map_pow,map_natCast]
  rfl

end
end Erdos366.Action
