import R68CoeffBase
import R68CoeffOver
import A64Tensor

namespace Erdos366.Rho
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62
open Erdos366.Action Erdos366.Columns NumberField
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)
local notation "p" => v.resPrime.val

variable (E : Type) [Field E] [NumberField E]

/-- Compatibility of the tensor action follows from compatibility on
its two factors. No uniform choice of representatives is needed. -/
theorem extend_change {ι R : Type} [CommRing R] {U : Ultrafilter ι}
    {X Y : ι → Type} [∀ i, CommRing (X i)] [∀ i, CommRing (Y i)]
    (r : ∀ i, X i →+* Y i) (φ : R →+* GermRing U.toFilter X)
    (ψ : R →+* GermRing U.toFilter Y) (hc : (GermRing.map r).comp φ = ψ)
    (x : Over E R) :
    GermRing.map (fun i => overMap E (r i)) (extend φ E x) = extend ψ E x := by
  subst ψ
  rw [← Over.sum x,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul,map_mul,map_mul,extend_left,extend_left,extend_right,extend_right,
    RingHom.comp_apply]
  obtain ⟨t,ht⟩ := GermRing.surj U.toFilter (φ (Over.proj d x))
  rw [← ht,GermRing.map_mk,GermRing.map_mk,GermRing.map_mk,GermRing.map_mk,GermRing.map_mk]
  simp only [overMap_left,overMap_right]

variable {n n' : ℕ} (m d : ℕ) (h : n ≤ n')
variable (r : ∀ i, T Z n' i →+* T Z n i)
variable (hr : ∀ i x (k : Fin n), (r i x).slot k = (x.slot (Fin.castLE h k))^(v.resPrime.val^d))
include hr

/-- Spectral.tex 7011–7019. Each fixed coefficient of the test-field
tensor has compatible representatives on an ultrafilter-large set. -/
theorem action_compat (a : (prism v.resPrime).R E) :
    ∀ᶠ i in Z.U, overMap E (r i) ((action Z E n' (m+d)).rep a i) =
      (action Z E n m).rep a i := by
  apply GermRing.eq.mp
  unfold action
  rw [← GermRing.map_mk (fun i => overMap E (r i)),represents,represents]
  exact extend_change E r _ _ (ordinary_change Z m d h r hr)
    (wrap E (prism v.resPrime).A a)

end
end Erdos366.Rho
