import SK317Mean
import SK317Cap
import SK316End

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


open Erdos366.Skeleton.ShortRows OAI.NumberTheory.Transcendence.Arith.Gauge
open Global366.Mark24 Read366
variable (D : Mesh)

omit [IsGalois ℚ E] in
theorem class317 (g : Gal(E/ℚ)) {s ρ : ℝ} (hs : 0 < s) (hr : 1 < ρ)
    (r : ℕ) (h : ∀ v : FinPlace E, (∃ m, resonant D s ρ v.resPrime m) →
      g x * frob v y = g y * frob v x → v.resPrime.val ≡ r [MOD 3]) :
    matching223 x y (g x) (g y) D s ρ ≤
      ∑ m ∈ Finset.range D.N, (order221 D m : ℝ) *
        ∑ p ∈ band315 D s ρ 3 r m, Real.log p.val := by
  refine (partMean223 x y (g x) (g y) D s ρ).le
    (mean317 E D (order221 D) 3 r hs hr) ?_
  rintro (v|v)
  · exact le_rfl
  rw [part223]
  split
  · rename_i he
    change (constQ200 D (order221 D) s ρ v.resPrime : ℝ) * Real.log v.resPrime.val ≤
      (quota317 D (order221 D) s ρ 3 r v.resPrime : ℝ) * Real.log v.resPrime.val
    by_cases hv : ∃ m, resonant D s ρ v.resPrime m
    · rw [quota317,ite_eq_left (h v hv he)]
    · simp [quota317,constOff200 D (order221 D) hv]
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

theorem ceiling317 {A : ℤ} {Z u : E} (hA : A ≤ -(2^60)) (hz : Z^2+Z+1=0)
    (hu : FullPoly (A:E) u=0) (ha : x/y = (1-u)/(Z-Z^2*u)) (hy : y ≠ 0)
    (hn : 0 < n) (he : Even n) (hD : partition d D)
    {ρ ε : ℝ} (hr : 1 < ρ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ g : Gal(E/ℚ), matching223 x y (g x) (g y) D (ρ^j) ρ ≤
      ρ^j * (2/3+ε) := by
  filter_upwards [match316 D hA hz hu ha hy hr,
    third317 d D hn he hD (by decide : Nat.Coprime 1 3) hr hε,
    third317 d D hn he hD (by decide : Nat.Coprime 2 3) hr hε] with j hj h₁ h₂
  intro g
  obtain ⟨r,hr',h⟩ := hj g
  apply (class317 D g (pow_pos (zero_lt_one.trans hr) j) hr r h).trans
  rcases hr' with rfl|rfl
  · exact h₁
  · exact h₂

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.class317
#print axioms Erdos366.Skeleton.Neutral.ceiling317
