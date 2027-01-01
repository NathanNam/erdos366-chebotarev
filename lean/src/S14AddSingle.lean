import S14AddReal
import S14AddStack

namespace Erdos366.Sep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles

open Erdos366.Jets Erdos366.Action Erdos366.Cyclic Erdos366.Rho
variable {E : Type} [Field E] [NumberField E] {l m : ℕ} {b : Set ℝ}
variable (Z : ScaledModel v κ)

variable {α : Type*} {X : ℝ}

variable [IsGalois ℚ E]

/-- Spectral 7394–7416. At a single aligned slot no simplicity of the
band is necessary for the mixed-order formula. -/
theorem one_slot (B : Frame Z (l+1) m b) (I : Sector) (a : Plane)
    (s : ℤ) (g : Fontaine.Branch v.resPrime E)
    {J n : ℕ} {u : Tilt v.resPrime} (hu : u ≠ 0) (hx : 0 < nu v.resPrime u)
    (hc : nu v.resPrime u ≤ ceiling v.resPrime (l+1) m)
    (he : (p:ℝ)^s * nu v.resPrime u ≤ (n:ℝ)*Real.log p)
    (hJ : 1 ≤ J) (hl : J+n-1 ≤ l+1)
    (S : Finset α) (o : α → ℕ) (f : α → ℝ → ℝ)
    (ho : ∀ i ∈ S, o i ≤ J) (hf : ∀ i ∈ S, Window 0 (f i))
    (hs : ∀ i ∈ S, ∀ᵐ t ∂logHaar, t ∉ b → f i t = 0)
    (hd : ∀ i ∈ S, ∀ᵐ t ∂logHaar, t ∈ b → t * f i t ≤ nu v.resPrime u) :
    (stack a S fun i => ((unshifted Z E (l+1) m I (f i)).shift a).transfer
      ((action Z E (l+1) m).act ((slotXi (prism v.resPrime) s g) ^ o i))
      (Probe.tap a)).cap a =
      BProbe.scale Z.U I (∑ k ∈ Finset.range J,
        ∫ r, high (S.filter fun i => k < o i) f r ∂logHaar) := by
  obtain ⟨P,hP⟩ := exact_family Z E B I ⟨hx.le,hc⟩ S f hf hs hd
  let C := action Z E (l+1) m
  let ξ := slotXi (prism v.resPrime) s g
  let A := fun U => ∫ r, high U f r ∂logHaar
  have hst (i : α) (hi : i ∈ S) : (P i).Stable := by
    obtain ⟨k,hk,hk',_,hp⟩ := (hP i hi).2
    rw [hp]
    exact stable_multi Z E _ (stable_one Z I _)
  have hreal (j : ℕ) (hj : j ≤ J) :
      ∃ η, ∀ U ⊆ S, Realizes C (ξ^j) η (U.sup P) (j * A U) := by
    obtain ⟨η,hη⟩ := paired_series s g hu he (show j+n-1 ≤ l+1 by omega)
    exact ⟨η,fun U hU => high_real Z B I hu hx hc (Nat.cast_nonneg j)
      hη U P f (fun i hi => (hP i (hU hi)).2)⟩
  obtain ⟨η,hη⟩ := hreal 1 hJ
  have hu1 (U : Finset α) (hU : U ⊆ S) : C.ker ξ (U.sup P) = C.star η (U.sup P) := by
    simpa only [pow_one] using (hη U hU).1
  have ht := tower_cap C ξ η S P A hst hu1 J
    (fun U hU j hj => ((hreal j hj).choose_spec U hU).2) o ho
  have eq : (stack a S fun i => ((unshifted Z E (l+1) m I (f i)).shift a).transfer
      (C.act (ξ ^ o i)) (Probe.tap a)) =
      stack a S (fun i => (C.ker (ξ ^ o i) (P i)).raw.shift a) := by
    apply stack_congr
    intro i hi
    rw [(hP i hi).1,shift_ker]
  exact (congrArg (fun Q => Probe.cap Q a) eq).trans
    ((stack_size a S (fun i => C.ker (ξ ^ o i) (P i))).trans (congrArg _ ht))

end
end Erdos366.Sep
