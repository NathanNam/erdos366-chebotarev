import SK1176Arch
import SK1176Five
import SK1158Mode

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
    (t : (K →+* ℂ) → S → ℝ) [Fintype A]


variable {ι : S → Type} [Fintype S] [∀ s, Fintype (ι s)]
    [Nonempty A] [Fintype X] [Nonempty X] [Nonempty P] [Fintype (Var X ι → Bool)]
    (M : S → Prop) (m : S → ℝ) (R : Rig F X ι)
    (ρ : (K →+* ℂ) → ∀ s, ι s → ℝ)

include hw in
theorem ordinary1176 (hb : 2 ≤ b) (hsize : b^2 ≤ Nat.card X)
    (V : View Plane X) (hV : V.Separates) (site : S → Plane)
    (ht : ∀ φ s, 0 < t φ s) (hm : ∀ s, M s → 0 < m s)
    (hmodes : ∀ s, M s → ∃ g : Bool ≃ ι s,
      (∀ φ i, ρ φ s (g i) = rho1158 x t φ s i) ∧
      ∀ i u, R.coeff s (g i) u = coeff1158 P b w split (fun a => e ∘ x a) v s i u)
    (hr : ∀ (σ : F →+* ℂ) s, ¬M s → ∀ u,
      ∃ (g : Fin 3 ≃ ι s) (c z : ℂ) (V₀ : ℝ) (n : ℕ) (a : Fin n → ℂ) (w₀ : ℂ),
        c ≠ 0 ∧ ‖z‖ ≤ exp V₀ ∧ n ≤ 3 ∧ (∀ j, ‖a j‖ ≤ 1) ∧ ‖w₀‖ ≤ 1 ∧
        (∀ i, ρ (σ.comp e) s (g i) = rRate1176 (log ‖c‖) V₀ i) ∧
        ∀ i, σ (R.coeff s (g i) u) = (![c*z,c*(∑ j, a j),w₀] : Fin 3 → ℂ) i)
    (C₀ : ℝ) :
    (raw1172 R b (by omega) hsize V hV site).Arch e
      (fun σ => mixedRadius1176 M (ρ σ) m (C₀+1/2) b)
      (fun _ => ∑ s, if M s then b * (m s / 2 * (1+1/(b:ℝ)^2)) else 0) id := by
  have bp : 0 < b := by omega
  suffices H : (cut1158 R b bp hsize).Arch e
      (fun σ => mixedRadius1176 M (ρ σ) m (C₀+1/2) b)
      (fun _ => ∑ s, if M s then b * (m s / 2 * (1+1/(b:ℝ)^2)) else 0) id from H
  apply cutArch1158
  refine mixedArch1176 M R e (C₀+1/2) b ρ m (fun _ => 1+1/(b:ℝ)^2)
    (by exact_mod_cast bp) hm ?_ ?_
  · intro σ s hs
    obtain ⟨g,hρ,hg⟩ := hmodes s hs
    rw [← Equiv.sum_comp g]
    simp only [hρ,hg]
    exact moment1158 P b w hw split e x v t hb ht σ s
  · intro σ s hs u
    obtain ⟨g,c,z,V₀,n,a,w₀,hc,hz,hn,ha,hw₀,hρ,hg⟩ := hr σ s hs u
    rw [← Equiv.sum_comp g]
    simp only [hρ,hg]
    exact five1176 hc hz (by simpa using hn : Fintype.card (Fin n) ≤ 3) ha hw₀

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ordinary1176
