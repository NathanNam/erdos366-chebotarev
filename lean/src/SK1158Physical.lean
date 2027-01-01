import SK1158Cut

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


open Erdos366.Noise Finset Real Gauss PowerPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators
set_option maxHeartbeats 3800000
set_option maxRecDepth 50000

variable {K F X A S : Type} [Field K] [Field F]
    (P : Finset Nat.Primes) (b : ℕ) (w : P → F)
    (hw : ∀ p : P, IsPrimitiveRoot (w p) (gridSize b p.val - 1))
    (split : S → X ≃ A × letters996 P b)
    (e : K →+* F)
    (x : S → A → K) (v : S → X → letters996 P b)



variable [Fintype X] [Nonempty X] [Fintype S]

/-- Evaluation after U,UV substitution, for the paper's actual range of powers. -/
theorem physical1158 (hb : 0 < b) (hsize : b^2 ≤ Nat.card X)
    (env : Env X) (tap : View Plane X) (hz : tap.Has 0 id) (top : S → ℝ)
    (hi : ∀ a j, IsIntegral ℤ (e (x a j)))
    (σ : F →+* ℂ) (z : Var X (fun _ : S => Bool) → ℂ) (s : S)
    (U V : ℂ) (hu : sig z s false = U) (hv : sig z s true = U*V)
    (k : Fin (b^2)) (u : X) :
    let R := rig1158 P b w split (fun a => e ∘ x a) v env tap hz top hw hi
    MvPolynomial.eval₂Hom σ z ((cut1158 R b hb hsize).coeff s k u) =
      PowerPrice.mark z s (Fin.castLE hsize k) *
      (U * ((σ.comp e) (x s (split s u).1) + σ (word1135 P b w (split s u).2)
        + V * σ (word1135 P b w (v s u)))) ^ k.val := by
  intro R
  rw [value1158]
  have hs : R.signal σ (sig z) s u =
      U * ((σ.comp e) (x s (split s u).1) + σ (word1135 P b w (split s u).2)
        + V * σ (word1135 P b w (v s u))) := by
    rw [Rig.signal,Fintype.sum_bool,hu,hv]
    simp only [R,rig1158,coeff1158,Bool.false_eq_true,↓reduceIte,map_add,Function.comp_apply,
      RingHom.comp_apply]
    ring
  rw [hs]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.physical1158
