import T68Local
import T68Reduction

namespace Erdos366.Tile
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
variable {E : Type} [Field E] [NumberField E] {n L l m j r : ℕ} {b : Set ℝ}
variable {X x : ℝ} {u : Tilt v.resPrime}

variable (Z : ScaledModel v κ) (I : Sector)

variable {q : Nat.Primes} (G : Fontaine.Branch q E)
local notation "A" => IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers E (place G)
local notation "F" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E (place G)

/-- The local alphabet, viewed directly in the completion. -/
abbrev LocalAlphabet (u : A) (j : ℕ) := ↥A ⧸ Ideal.span ({u^j} : Set A)

theorem finite_local (u : A) (hu : Valued.v (algebraMap A F u) = WithZero.exp (-1 : ℤ)) (j : ℕ) :
    Finite (LocalAlphabet G u j) :=
  Finite.of_surjective (localEquiv (place G) u hu j) (localEquiv (place G) u hu j).surjective

def localProject (hj : j ≤ (place G).e * L)
    (u : A) (hu : Valued.v (algebraMap A F u) = WithZero.exp (-1 : ℤ)) :
    ModO E (q.val^L) →+* LocalAlphabet G u j :=
  (localEquiv (place G) u hu j).toRingHom.comp (project G hj)

theorem localProject_mod (hj : j ≤ (place G).e * L)
    (u : A) (hu : Valued.v (algebraMap A F u) = WithZero.exp (-1 : ℤ)) (x : 𝓞 E) :
    localProject G hj u hu (modO (q.val^L) x) =
      Ideal.Quotient.mk (Ideal.span ({u^j} : Set A)) (algebraMap (𝓞 E) A x) := by
  rw [localProject,RingHom.comp_apply,project_mod]
  exact localEquiv_mk _ u hu j x

theorem local_pull (hj : j ≤ (place G).e * L)
    (u : A) (hu : Valued.v (algebraMap A F u) = WithZero.exp (-1 : ℤ)) (a t : ℝ) :
    letI := finite_local G u hu j
    ((Probe.tap (up t)).pull (up a) (fun _ => (project G hj).toAddMonoidHom) :
      Probe Z.series I (fun _ => ModO E (q.val^L))) =
    (Probe.tap (up t)).pull (up a) (fun _ => (localProject G hj u hu).toAddMonoidHom) := by
  have := finite_local G u hu j
  let e := localEquiv (place G) u hu j
  apply le_antisymm
  · apply Probe.le_iff.mpr
    intro Ω x hx
    obtain ⟨hf,hx⟩ := World.has_pull.mp hx
    refine World.has_pull.mpr ⟨hf,?_⟩
    have h := hx.post_tap (fun _ y => e.symm y)
    change Ω.Has (Probe.tap (up t) : Probe Z.series I (fun _ => Alphabet G j)) (fun i ω => e.symm (e (project G hj (x i ω)))) at h
    simp only [RingEquiv.symm_apply_apply] at h
    exact h
  · apply Probe.le_iff.mpr
    intro Ω x hx
    obtain ⟨hf,hx⟩ := World.has_pull.mp hx
    exact World.has_pull.mpr ⟨hf,hx.post_tap (fun _ y => e y)⟩

end
end Erdos366.Tile
