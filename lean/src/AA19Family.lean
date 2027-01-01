import Y19Stabilization
import S14Bands

namespace Erdos366.Cells
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
variable {p : Nat.Primes} {β γ : Type}

/-- Original frequency sets, without any restriction on their rows. -/
structure Family (p : Nat.Primes) (β : Type) where
  active : β → Set ℝ
  band : ∀ j, IsBand (active j)

def base (p : Nat.Primes) : Set ℝ := Ico 1 (p.val : ℝ)

def pattern (A : Family p β) (u : ℝ) : Set (ℤ × β) :=
  {z | (p.val:ℝ)^z.1 * u ∈ A.active z.2}

theorem power_piece {u : ℝ} (hu : u ∈ base p) (r : ℤ) :
    (p.val:ℝ)^r * u ∈ Ico ((p.val:ℝ)^r) ((p.val:ℝ)^(r+1)) := by
  have hp := zero_lt_one.trans (Read366.pgt p)
  refine ⟨le_mul_of_one_le_right (zpow_pos hp _).le hu.1,?_⟩
  rw [zpow_add_one₀ hp.ne']
  exact mul_lt_mul_of_pos_left hu.2 (zpow_pos hp _)

theorem coordinates (p : Nat.Primes) {x : ℝ} (hx : 0 < x) :
    ∃ r : ℤ, ∃ u ∈ base p, (p.val:ℝ)^r * u = x := by
  obtain ⟨r,hr⟩ := exists_mem_Ico_zpow hx (Read366.pgt p)
  have hp := zero_lt_one.trans (Read366.pgt p)
  have hc := zpow_pos hp r
  refine ⟨r,x/(p.val:ℝ)^r,⟨(one_le_div hc).mpr hr.1,(div_lt_iff₀ hc).mpr ?_⟩,
    mul_div_cancel₀ x hc.ne'⟩
  rw [mul_comm,← zpow_add_one₀ hp.ne']
  exact hr.2

theorem unique_coordinates {r s : ℤ} {u v : ℝ} (hu : u ∈ base p) (hv : v ∈ base p)
    (h : (p.val:ℝ)^r * u = (p.val:ℝ)^s * v) : r = s ∧ u = v := by
  have hr := power_piece hu r
  rw [h] at hr
  have he := piece_unique (Read366.pgt p) hr (power_piece hv s)
  subst s
  exact ⟨rfl,mul_left_cancel₀ (zpow_pos (zero_lt_one.trans (Read366.pgt p)) r).ne' h⟩

variable [Fintype β] (A : Family p β)

theorem finite_window : ∃ T : Finset ℤ, 0 ∈ T ∧ ∀ u ∈ base p, ∀ z ∈ pattern A u, z.1 ∈ T := by
  have h := Bands.band_total A.active A.band Finset.univ
  obtain ⟨S,_,hS⟩ := band_cover (Read366.pgt p) h
  refine ⟨insert 0 S,Finset.mem_insert_self ..,?_⟩
  intro u hu z hz
  obtain ⟨i,hi,hx⟩ := hS ((p.val:ℝ)^z.1*u)
    (mem_iUnion₂.mpr ⟨z.2,Finset.mem_univ _,hz⟩)
  rw [piece_unique (Read366.pgt p) (power_piece hu z.1) hx]
  exact Finset.mem_insert_of_mem hi

theorem measurable_pattern (s : Set (ℤ × β)) :
    MeasurableSet {u | pattern A u = s} := by
  rw [show {u | pattern A u = s} = ⋂ z, {u | z ∈ pattern A u ↔ z ∈ s} by
    ext u; simp only [mem_ofPred_eq,mem_iInter,Set.ext_iff]]
  apply MeasurableSet.iInter
  intro z
  have hm : MeasurableSet {u | z ∈ pattern A u} :=
    (A.band z.2).measurable.preimage (measurable_const.mul measurable_id)
  by_cases hz : z ∈ s
  · simpa only [hz,iff_true] using hm
  · simp only [hz,iff_false]
    exact hm.compl

end
end Erdos366.Cells
