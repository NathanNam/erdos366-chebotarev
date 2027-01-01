import SK211Clear
import SK199Away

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


open ShortRows Global366.GainLink.Packet Global366.GainLink Global366.RealLocal
variable (b : Stage d)

omit [IsGalois ℚ E] in
theorem lateUnit211 (D : Mesh) {ρ : ℝ} (hρ : 1 < ρ) {a : E} (ha : a ≠ 0) :
    ∀ᶠ j : ℕ in atTop, ∀ (p : Nat.Primes) (v : PPlace E p.val) (m : ℕ),
      resonant D (ρ^j) ρ p m → v.val.abv a = 1 := by
  filter_upwards [awayValue199 D a hρ,awayValue199 D a⁻¹ hρ] with j h₁ h₂
  intro p v m h
  exact le_antisymm (h₁ p v m h) (by
    have hin := h₂ p v m h
    rw [map_inv₀, inv_le_one₀ (v.val.abv.pos ha)] at hin
    exact hin)

/-- Choose the denominators for each of finitely many rows before
using the eventual unit property. There is no dependence on a choice
of short sheet or on the number of other bands in the test. -/
theorem lateClear211 (hp : padded d b) {ρ : ℝ} (hρ : 1 < ρ) :
    ∀ᶠ j : ℕ in atTop, ∀ (σ g : Gal(E/ℚ)) (m : Fin d.mesh.N) (k : Coord n S),
      let u := (d.mesh.z m.val + d.mesh.z (m.val+1))/2
      let q := finalOrders d.scalar n g u k
      0 < q → ∀ (p : Nat.Primes) (v : PPlace E p.val),
      resonant d.mesh (ρ^j) ρ p m.val →
      ∃ (M : 𝓞 E) (a : Active211 d g u q → 𝓞 E), v.val.abv (σ (M:E)) = 1 ∧
        ∀ t : Coord n S, ((∑ i, a i * b.rows (.inl i.val) t : 𝓞 E) : E) =
          (M : E) * d.rows.finalRows g u k t := by
  refine eventually_all.mpr fun σ => eventually_all.mpr fun g =>
    eventually_all.mpr fun m => eventually_all.mpr fun k => ?_
  let u := (d.mesh.z m.val + d.mesh.z (m.val+1))/2
  have h₀ := bandPos183 d.mesh m.isLt.le
  have h₁ := bandPos183 d.mesh (show m.val+1 ≤ d.mesh.N from m.isLt)
  have hu : 0 < u := div_pos (add_pos h₀ h₁) two_pos
  by_cases hq : 0 < finalOrders d.scalar n g u k
  · obtain ⟨M,a,hM,he⟩ := clear211 d b hp g hu hq k le_rfl
    have hn : σ (M:E) ≠ 0 := (map_ne_zero σ).mpr (by exact_mod_cast hM)
    filter_upwards [lateUnit211 d.mesh hρ hn] with j hj
    exact fun _ p v hr => ⟨M,a,hj p v m.val hr,he⟩
  exact Eventually.of_forall fun _ h => (hq h).elim

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lateUnit211
#print axioms Erdos366.Skeleton.Neutral.lateClear211
