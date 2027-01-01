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

variable [Fintype A] [Nonempty A] [Fintype X] [Nonempty X] [Nonempty P]
    [Fintype S] [Fintype (Var X (fun s => keys1177 (l s)) → Bool)]
    (hc : ∀ s, IsIntegral ℤ (e (c s)))
    (hi : ∀ s j, l s = true → IsIntegral ℤ (e (x s j)))
    (hr : ∀ s j, l s ≠ true → IsIntegral ℤ (e (c s * x s j)))

theorem arch1177 (hb : 2 ≤ b) (hsize : b^2 ≤ Nat.card X)
    (env : Env X) (V : View Plane X) (hV : V.Separates) (site : S → Plane)
    (ht : ∀ φ s, 0 < t φ s) (m : S → ℝ) (hm : ∀ s, l s = true → 0 < m s)
    (hn : ∀ s, l s ≠ true → n s ≤ 3) (hc₀ : ∀ s, c s ≠ 0)
    (hB : ∀ (φ : K →+* ℂ) s, l s ≠ true → ∀ j, ‖φ (x s j)‖ ≤ exp (B φ s))
    (C₀ : ℝ) :
    let R := rig1177 P b w split e x v l c n a env hw hc hi hr
    (raw1172 R b (by omega) hsize V hV site).Arch e
      (fun σ => mixedRadius1176 (fun s => l s = true)
        (radii1177 x t l c B σ) m (C₀+1/2) b)
      (fun _ => ∑ s, @ite ℝ (l s = true) (Classical.propDecidable _) (b * (m s / 2 * (1+1/(b:ℝ)^2))) 0) id := by
  intro R
  refine ordinary1176 P b w hw split e x v t (fun s => l s = true) m R (radii1177 x t l c B)
    hb hsize V hV site ht hm ?_ ?_ C₀
  · intro s hs
    obtain ⟨g,hg⟩ := left1177 _ hs
    refine ⟨g,?_,?_⟩
    · intro φ i
      unfold radii1177
      rw [hg]
    intro i u
    simp only [R,rig1177,table1177,hg]
  intro σ s hs u
  obtain ⟨g,hg⟩ := right1177 _ hs
  have hv (a : letters996 P b) : ‖σ (word1135 P b w a)‖ ≤ 1 := by
    obtain ⟨k,hk,he⟩ := torsion1145 P b w hw a
    exact le_of_eq (Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,he,map_one]) hk.ne')
  refine ⟨g,(σ.comp e) (c s),(σ.comp e) (x s (split s u).1),B (σ.comp e) s,
    n s,fun j => σ (word1135 P b w (a s j u)),σ (word1135 P b w (v s u)),
    (map_ne_zero (σ.comp e)).mpr (hc₀ s),hB _ s hs _,hn s hs,fun _ => hv _,hv _,?_,?_⟩
  · intro i
    unfold radii1177
    rw [hg]
  intro i
  simp only [R,rig1177,table1177,hg]
  fin_cases i <;> simp [map_sum]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.arch1177
