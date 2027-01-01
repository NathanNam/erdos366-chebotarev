import SK1177Rig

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
    (t : (K →+* ℂ) → S → ℝ)

    (l : S → Bool) (c : S → K) (n : S → ℕ)
    (a : ∀ s, Fin (n s) → X → letters996 P b)
    (B : (K →+* ℂ) → S → ℝ)

variable [Fintype X] [Nonempty X] 
    [Fintype S]
    (hc : ∀ s, IsIntegral ℤ (e (c s)))
    (hi : ∀ s j, l s = true → IsIntegral ℤ (e (x s j)))
    (hr : ∀ s j, l s ≠ true → IsIntegral ℤ (e (c s * x s j)))


variable {L : Type} [Field L] (σ : F →+* L) (env : Env X)
    (hb : 0 < b) (hsize : b^2 ≤ Nat.card X)
    (V : View Plane X) (hV : V.Separates) (site : S → Plane)

theorem physicalR1177 (s : S) (hs : l s ≠ true) :
    let R := rig1177 P b w split e x v l c n a env hw hc hi hr
    ∃ g : Fin 3 ≃ keys1177 (l s),
      ∀ (z : Var X (fun s => keys1177 (l s)) → L) (U D W : L),
      sig z s (g 0) = U → sig z s (g 1) = U * D → sig z s (g 2) = U * W →
      ∀ (k : Fin (b^2)) (u : X),
      MvPolynomial.eval₂Hom σ z ((raw1172 R b hb hsize V hV site).coeff s k u) =
        PowerPrice.mark z s (Fin.castLE hsize k) *
        (U * ((σ.comp e) (c s) * (σ.comp e) (x s (split s u).1) +
          D * (σ.comp e) (c s) * (∑ j, σ (word1135 P b w (a s j u))) +
          W * σ (word1135 P b w (v s u)))) ^ k.val := by
  intro R
  obtain ⟨g,hg⟩ := right1177 _ hs
  refine ⟨g,?_⟩
  intro z U D W hu hd hw' k u
  rw [show (raw1172 R b hb hsize V hV site).coeff s k u =
       R.trial.coeff s (Fin.castLE hsize k) u from rfl,R.trial_eval]
  have hsig : R.signal σ (sig z) s u =
        U * ((σ.comp e) (c s) * (σ.comp e) (x s (split s u).1) +
          D * (σ.comp e) (c s) * (∑ j, σ (word1135 P b w (a s j u))) +
          W * σ (word1135 P b w (v s u))) := by
    rw [Rig.signal,← Equiv.sum_comp g]
    simp only [R,rig1177,table1177,hg]
    simp [Fin.sum_univ_three,hu,hd,hw',map_sum]
    ring
  rw [hsig]
  rfl

theorem physicalM1177 (s : S) (hs : l s = true) :
    let R := rig1177 P b w split e x v l c n a env hw hc hi hr
    ∃ g : Bool ≃ keys1177 (l s),
      ∀ (z : Var X (fun s => keys1177 (l s)) → L) (U W : L),
      sig z s (g false) = U → sig z s (g true) = U * W →
      ∀ (k : Fin (b^2)) (u : X),
      MvPolynomial.eval₂Hom σ z ((raw1172 R b hb hsize V hV site).coeff s k u) =
        PowerPrice.mark z s (Fin.castLE hsize k) *
        (U * ((σ.comp e) (x s (split s u).1) + σ (word1135 P b w (split s u).2) +
          W * σ (word1135 P b w (v s u)))) ^ k.val := by
  intro R
  obtain ⟨g,hg⟩ := left1177 _ hs
  refine ⟨g,?_⟩
  intro z U W hu hw' k u
  rw [show (raw1172 R b hb hsize V hV site).coeff s k u =
       R.trial.coeff s (Fin.castLE hsize k) u from rfl,R.trial_eval]
  have hsig : R.signal σ (sig z) s u =
        U * ((σ.comp e) (x s (split s u).1) + σ (word1135 P b w (split s u).2) +
          W * σ (word1135 P b w (v s u))) := by
    rw [Rig.signal,← Equiv.sum_comp g]
    simp only [R,rig1177,table1177,hg]
    simp [hu,hw',coeff1158]
    ring
  rw [hsig]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.physicalR1177
#print axioms Erdos366.Skeleton.Neutral.physicalM1177
