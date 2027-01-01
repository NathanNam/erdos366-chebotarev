import Y69Column
import Y69Chain

namespace Erdos366.Cyclic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone Erdos366.Columns
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
open Erdos366.Action
variable {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, CommRing (Y i)]
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62
open OAI.NumberTheory.Beal.Jets
variable {q : Nat.Primes}

variable {S : Type} [CommRing S] [Algebra (prism q).A S]
variable (C : Coeff u S Y) (D : Coeff u (prism q).A X) (e : ∀ i, X i →+* Y i)
variable (h : Compatible C D e)
variable (M : BProbe L I Y) (F : BProbe L I X) (x R : ℝ)

def Single (D : Coeff u (prism q).A X) (F : BProbe L I X) (x R : ℝ) : Prop :=
  ∀ z : Tilt q, z ≠ 0 → nu q z ≤ x →
  ∀ P ≤ F, D.star (q.val:(prism q).A) P = ⊥ → D.star (bracket q z) P = ⊥ →
    P.cap ≤ nu q z * R

theorem one_step (hm : M.Stable) (he : M.pull (fun i => (e i).toAddMonoidHom) ≤ F)
    (hs : Single D F x R) (Q : BProbe L I Y) (hq : Q ≤ M) (w : S)
    (z : Tilt q) (hz : z ≠ 0) (hy : nu q z ≤ x)
    (hp : (q.val:(prism q).A) • w ∈ columns C D e h Q)
    (ht : bracket q z • w ∈ columns C D e h Q) :
    ∃ U ≤ Q, w ∈ columns C D e h U ∧ Q.cap - U.cap ≤ nu q z * R := by
  rw [mem_columns,read_smul C D e h] at hp ht
  have bound := hs z hz hy _ (read_le C e F M Q hm hq he w) hp ht
  obtain ⟨hle,hk⟩ := (le_correction (correction Q (col C e w)) Q _).mp le_rfl
  refine ⟨_,hle,?_,?_⟩
  · rw [mem_columns,read_pull,le_bot_iff.mp hk]
  · rw [cap_correction,sub_sub_cancel,← read_pull]
    exact bound

theorem one_sided (hm : M.Stable) (he : M.pull (fun i => (e i).toAddMonoidHom) ≤ F)
    (hs : Single D F x R)
    (hf : ∀ Q : BProbe L I Y, (∀ w, w ∈ columns C D e h Q) → Q.cap = 0)
    (a : S) (J : Ideal S) (hj : J ≤ ann C M ⊔ Ideal.span ({a} : Set S)) {r : ℝ}
    (hr : let _ := Module.compHom (S ⧸ J) (algebraMap (prism q).A S)
          NaturalSeries q x (S ⧸ J) r) :
    (C.ker a M).cap ≤ r * R := by
  let _ := Module.compHom (S ⧸ J) (algebraMap (prism q).A S)
  let π : S →ₗ[(prism q).A] (S ⧸ J) :=
    { toFun := Ideal.Quotient.mk J
      map_add' := map_add _
      map_smul' := by
        intro r x
        rw [Algebra.smul_def]
        exact (map_mul (Ideal.Quotient.mk J) _ _).trans (Algebra.smul_def _ _).symm }
  have hker : J ≤ ann C (C.ker a M) := hj.trans (sup_le
    (reverse_ann C (C.ker_le a M)) (by rw [Ideal.span_singleton_le_iff_mem]; exact C.kill_ker a M))
  refine quotient_bound (P := BProbe L I Y) (q := q) (S := S) (N := S ⧸ J) (fun P => P.cap) (columns C D e h) π (C.ker a M) x R
    (Ideal.Quotient.mk_surjective) (col_anti C D e h) ?_ ?_ hf hr
  · intro w hw
    exact of_ann C D e h _ (hker (Ideal.Quotient.eq_zero_iff_mem.mp hw))
  · intro Q hq
    exact one_step C D e h M F x R hm he hs Q (hq.trans (C.ker_le a M))

end
end Erdos366.Cyclic
