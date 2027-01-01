import DegreeContact

/-! The six remaining rows fit into two triples. Their determinant
product is a rational quadratic in the cube coordinate. The identities
also hold in positive characteristic. -/
namespace Global366
open Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

def sevenForm {R : Type} [CommRing R] (t : R) := 343*t^2+286*t+343

section
variable {R : Type} [CommRing R] {Z : R}

def sevenDet (Z u : R) (r : ℤ × ℤ) := (r.1:R)*(Z-Z^2*u) - r.2*(1-u)

theorem seven_first (hz : Z^2+Z+1=0) (u : R) :
    let d := sevenDet Z u
    d (1,-3) * d (2,1) * d (3,-2) = u^3 - 18*Z*(u^3+1) - 19 := by
  simp [sevenDet]
  rw [show Z^2 = -Z-1 by linear_combination hz]
  linear_combination (-7*u^3-u^2+19*u+Z*(6*u^3+18*u^2+18*u+6)+13)*hz

theorem seven_second (hz : Z^2+Z+1=0) (u : R) :
    let d := sevenDet Z u
    d (1,2) * d (2,-3) * d (3,-1) = 1 - 18*Z*(u^3+1) - 19*u^3 := by
  simp [sevenDet]
  rw [show Z^2 = -Z-1 by linear_combination hz]
  linear_combination (13*u^3+19*u^2-u+Z*(6*u^3+18*u^2+18*u+6)-7)*hz

theorem seven_product (hz : Z^2+Z+1=0) (u : R) :
    let d := sevenDet Z u
    d (1,-3) * d (2,1) * d (3,-2) * (d (1,2) * d (2,-3) * d (3,-1)) =
      -sevenForm (u^3) := by
  dsimp only
  rw [seven_first hz,seven_second hz,sevenForm]
  linear_combination 324*(u^3+1)^2 * hz

theorem seven_zero (hz : Z^2+Z+1=0) {u : R} {f : Flag} (hf : f.form = 7)
    (hd : sevenDet Z u (f.i,f.j) = 0) : sevenForm (u^3) = 0 := by
  let d := sevenDet Z u
  let L : Finset (ℤ × ℤ) := {(1,-3),(2,1),(3,-2),(1,2),(2,-3),(3,-1)}
  have hl : ∃ r ∈ L, d r = 0 := by
    have he : shortLines.filter (fun q => lineForm q = 7) = L := by unfold L; decide +kernel
    rcases shortFlag_mem f ((below_cutoff_iff _).mpr (by omega)) with h|h
    · exact ⟨(f.i,f.j),he ▸ mem_filter.mpr ⟨h,hf⟩,hd⟩
    · have hm : lineForm (-f.i,-f.j) = 7 := by simpa [lineForm,Flag.form] using hf
      refine ⟨(-f.i,-f.j),he ▸ mem_filter.mpr ⟨h,hm⟩,?_⟩
      change sevenDet Z u (-f.i,-f.j) = 0
      simp only [sevenDet,Int.cast_neg] at hd ⊢
      linear_combination -hd
  obtain ⟨r,hr,hd⟩ := hl
  simp only [L,mem_insert,mem_singleton] at hr
  have hp := seven_product hz u
  change d (1,-3) * d (2,1) * d (3,-2) * (d (1,2) * d (2,-3) * d (3,-1)) =
      -sevenForm (u^3) at hp
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simpa only [hd,zero_mul,mul_zero,zero_eq_neg] using hp
end
end
end Global366
#print axioms Global366.seven_product
#print axioms Global366.seven_zero
