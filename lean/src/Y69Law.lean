import Y69Correction

namespace Erdos366.Cyclic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone Erdos366.Columns
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
open Erdos366.Action

variable {R : Type} [CommRing R] (C : Coeff u R X) (a b : R)
variable {P Q : BProbe L I X} {x y : ℝ}

def Realizes (P : BProbe L I X) (x : ℝ) : Prop :=
  C.ker a P = C.star b P ∧ (C.ker a P).cap = x

theorem subpieces (h : (P ⊔ Q).cap = P.cap + Q.cap)
    {U V : BProbe L I X} (hu : U ≤ P) (hv : V ≤ Q) :
    (U ⊔ V).cap = U.cap + V.cap := by
  have he := BProbe.cap_modular P Q
  have hb : (U ⊓ V).cap ≤ (P ⊓ Q).cap := BProbe.cap_mono (inf_le_inf hu hv)
  linarith [BProbe.cap_modular U V, BProbe.cap_nonneg (U ⊓ V)]

theorem merge (hp : P.Stable) (hq : Q.Stable) (h : (P ⊔ Q).cap = P.cap + Q.cap)
    (hx : Realizes C a b P x) (hy : Realizes C a b Q y) :
    Realizes C a b (P ⊔ Q) (x + y) := by
  have ha := subpieces h (C.star_le hp a) (C.star_le hq a)
  have hb := subpieces h (C.ker_le a P) (C.ker_le a Q)
  have hk := C.cap_add a (P ⊔ Q)
  rw [C.star_sup,ha,h] at hk
  have he : C.ker a P ⊔ C.ker a Q = C.ker a (P ⊔ Q) :=
    BProbe.eq_of_cap_le (sup_le (C.ker_mono a le_sup_left) (C.ker_mono a le_sup_right))
      (by rw [hb]; linarith [C.cap_add a P, C.cap_add a Q])
  unfold Realizes
  rw [← he,hb,hx.2,hy.2,C.star_sup,hx.1,hy.1]
  exact ⟨rfl,rfl⟩

theorem closed (D F : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ Q ≤ P, ∃ y, Realizes C a b Q y ∧
      P.cap ≤ Q.cap + ε * D ∧ x ≤ y + ε * F ∧ y ≤ x) :
    Realizes C a b P x := by
  have hlim (u v : ℝ) (k : ℝ) (he : ∀ ε : ℝ, 0 < ε → u ≤ v + ε * k) : u ≤ v := by
    have hl : Tendsto (fun ε : ℝ => v + ε * k) (nhdsWithin 0 (Ioi 0)) (nhds v) := by
      have hi : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (hi.mul_const k).const_add v
    exact ge_of_tendsto hl (eventually_mem_nhdsWithin.mono he)
  have lo : x ≤ (C.ker a P ⊓ C.star b P).cap := by
    apply hlim _ _ F
    intro ε he
    obtain ⟨Q,hq,y,⟨hb,hc⟩,_,hl,_⟩ := h ε he
    have hh := BProbe.cap_mono (le_inf (C.ker_mono a hq) (hb.le.trans (C.star_mono b hq)))
    exact hl.trans (add_le_add_left (hc.ge.trans hh) _)
  have ka : (C.ker a P).cap ≤ x := by
    apply hlim _ _ D
    intro ε he
    obtain ⟨Q,hq,y,⟨_,hc⟩,hm,_,hu⟩ := h ε he
    linarith [C.cap_add a P,C.cap_add a Q,BProbe.cap_mono (C.star_mono a hq)]
  have sb : (C.star b P).cap ≤ x := by
    apply hlim _ _ D
    intro ε he
    obtain ⟨Q,hq,y,⟨hb,hc⟩,hm,_,hu⟩ := h ε he
    rw [hb] at hc
    linarith [C.cap_add b P,C.cap_add b Q,BProbe.cap_mono (C.ker_mono b hq)]
  exact ⟨(BProbe.eq_of_cap_le inf_le_left (ka.trans lo)).symm.trans
    (BProbe.eq_of_cap_le inf_le_right (sb.trans lo)),
    ka.antisymm (lo.trans (BProbe.cap_mono inf_le_left))⟩

end
end Erdos366.Cyclic
