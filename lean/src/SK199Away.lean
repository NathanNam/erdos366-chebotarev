import SK183ScalarRun
import SK183BandAway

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


open Erdos366.Skeleton.ShortRows
variable (D : Mesh) {ρ : ℝ}

omit [IsGalois ℚ E] in
/-- Each fixed coefficient is integral on every sufficiently high
resonant fibre. The excluded set does not depend on the band index. -/
theorem awayValue199 (a : E) (hρ : 1 < ρ) :
    ∀ᶠ j : ℕ in atTop, ∀ (p : Nat.Primes) (v : PPlace E p.val) (m : ℕ),
      resonant D (ρ^j) ρ p m → v.val.abv a ≤ 1 := by
  have ha : ∀ᶠ w : FinPlace E in cofinite, w.abv a ≤ 1 :=
    Place.eventually_iff_fin.mp (Place.eventually_le_one a)
  let F := (eventually_cofinite.mp ha).image (fun w => w.resPrime)
  filter_upwards [bandAvoid183 D F.toFinset hρ] with j hj
  intro p v m hm
  by_contra h
  exact hj p (F.mem_toFinset.mpr ⟨v.val,h,Subtype.ext v.property⟩) ⟨m,hm⟩

omit [IsGalois ℚ E] in
/-- One scale threshold works for the entire conjugate coordinate
matrix, including zero entries. -/
theorem away199 (hρ : 1 < ρ) :
    ∀ᶠ j : ℕ in atTop, ∀ (p : Nat.Primes) (v : PPlace E p.val) (m : ℕ),
      resonant D (ρ^j) ρ p m → ∀ g : Gal(E/ℚ),
      v.val.abv (g x) ≤ 1 ∧ v.val.abv (g y) ≤ 1 ∧
      v.val.abv (g d.form.c) ≤ 1 ∧ v.val.abv (g d.form.d) ≤ 1 := by
  have h (a : E) : ∀ᶠ j : ℕ in atTop, ∀ g : Gal(E/ℚ),
      ∀ (p : Nat.Primes) (v : PPlace E p.val) (m : ℕ),
      resonant D (ρ^j) ρ p m → v.val.abv (g a) ≤ 1 :=
    eventually_all.mpr fun g => awayValue199 D (g a) hρ
  filter_upwards [h x,h y,h d.form.c,h d.form.d] with j hx hy hc hd
  exact fun p v m hm g => ⟨hx g p v m hm,hy g p v m hm,hc g p v m hm,hd g p v m hm⟩

omit [IsGalois ℚ E] in
/-- The same simultaneous bounds in the completion of each place. -/
theorem awayNorm199 (hρ : 1 < ρ) :
    ∀ᶠ j : ℕ in atTop, ∀ (p : Nat.Primes) (v : PPlace E p.val) (m : ℕ),
      resonant D (ρ^j) ρ p m → ∀ g : Gal(E/ℚ),
      ‖algebraMap E v.val.place.Completion (g x)‖ ≤ 1 ∧
      ‖algebraMap E v.val.place.Completion (g y)‖ ≤ 1 ∧
      ‖algebraMap E v.val.place.Completion (g d.form.c)‖ ≤ 1 ∧
      ‖algebraMap E v.val.place.Completion (g d.form.d)‖ ≤ 1 := by
  filter_upwards [away199 d D hρ] with j hj
  intro p v m hm g
  simp only [Place.norm_algebraMap]
  exact hj p v m hm g

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.awayValue199
#print axioms Erdos366.Skeleton.Neutral.away199
#print axioms Erdos366.Skeleton.Neutral.awayNorm199
