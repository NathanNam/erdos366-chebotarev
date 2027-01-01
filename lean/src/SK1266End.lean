import SK1265End
import SK1177Powers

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


omit [Fintype X] [Nonempty X] [Fintype S] in
theorem sum1266 (d : Bool) (p : keys1177 d → L) (r z y t w₀ : F)
    (h : d = true → r = 1 ∧ y = t) :
    (∑ i, p i * σ (choose1177 (fun j => if j then w₀ else z+t)
      (![r*z,r*y,w₀] : Fin 3 → F) d i)) =
    p (pick1261 d 0) * σ (r*z) + p (pick1261 d 1) * σ r * σ y +
      p (pick1261 d 2) * σ w₀ := by
  cases d with
  | false =>
    change (∑ i : Fin 3, p i * σ ((![r*z,r*y,w₀] : Fin 3 → F) i)) = _
    simp [Fin.sum_univ_three,pick1261,mul_assoc]
  | true =>
    obtain ⟨hr,hy⟩ := h rfl
    change (∑ i : Bool, p i * σ (if i then w₀ else z+t)) = _
    simp [pick1261,hr,hy]
    ring

omit [Fintype X] [Nonempty X] [Fintype S] in
theorem signal1266 (s : S) (u : X)
    (hs : l s = true → c s = 1 ∧
      (∑ j, word1135 P b w (a s j u)) = word1135 P b w (split s u).2)
    (p : ∀ s, keys1177 (l s) → L) :
    let R := rig1177 P b w split e x v l c n a env hw hc hi hr
    R.signal σ p s u =
      p s (pick1261 (l s) 0) * (σ.comp e) (c s * x s (split s u).1) +
      p s (pick1261 (l s) 1) * (σ.comp e) (c s) * (∑ j, σ (word1135 P b w (a s j u))) +
      p s (pick1261 (l s) 2) * σ (word1135 P b w (v s u)) := by
  intro R
  have he := sum1266 σ (l s) (p s) (e (c s)) (e (x s (split s u).1))
    (∑ j, word1135 P b w (a s j u)) (word1135 P b w (split s u).2)
    (word1135 P b w (v s u)) (fun h => ⟨by rw [(hs h).1,map_one],(hs h).2⟩)
  rw [Rig.signal]
  simpa only [R,rig1177,table1177,coeff1158,Function.comp_apply,RingHom.comp_apply,map_mul,
    map_sum] using! he

theorem powers1266 (s : S)
    (hs : l s = true → c s = 1 ∧
      ∀ u, (∑ j, word1135 P b w (a s j u)) = word1135 P b w (split s u).2)
    (z : Var X (fun j => keys1177 (l j)) → L) (k : Fin (b^2)) (u : X) :
    let R := rig1177 P b w split e x v l c n a env hw hc hi hr
    MvPolynomial.eval₂Hom σ z ((raw1172 R b hb hsize V hV site).coeff s k u) =
      PowerPrice.mark z s (Fin.castLE hsize k) *
      (sig z s (pick1261 (l s) 0) * (σ.comp e) (c s * x s (split s u).1) +
      sig z s (pick1261 (l s) 1) * (σ.comp e) (c s) * (∑ j, σ (word1135 P b w (a s j u))) +
      sig z s (pick1261 (l s) 2) * σ (word1135 P b w (v s u))) ^ k.val := by
  intro R
  rw [show (raw1172 R b hb hsize V hV site).coeff s k u =
       R.trial.coeff s (Fin.castLE hsize k) u from rfl,R.trial_eval]
  rw [show R.signal σ (sig z) s u = _ from
    signal1266 P b w hw split e x v l c n a hc hi hr σ env s u
      (fun h => ⟨(hs h).1,(hs h).2 u⟩) (sig z)]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sum1266
#print axioms Erdos366.Skeleton.Neutral.signal1266
#print axioms Erdos366.Skeleton.Neutral.powers1266
