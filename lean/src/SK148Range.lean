import SK148Runs

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Global366.RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8000

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ)

variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G) (l k : ℕ)
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
variable (Z : ScaledModel v.val a.κ₀) (m : ℕ) [NeZero m]

/- The precision can dominate any independent finite cutoff. No
estimate of the length of the meet is used in this existence result. -/
omit [IsGalois ℚ E] in
theorem commonRange (r : ℕ) (hr : 0 < r) (C : ℕ) :
    ∃ (m : ℕ) (_ : NeZero m) (_ : r ∣ m) (F : JetRange (G := G) d p v m),
      C ≤ F.prec ∧ r * v.val.resPrime.val ^ C ∣ m := by
  let q := v.val.resPrime
  have hq : 1 < (q.val : ℝ) := by exact_mod_cast q.property.one_lt
  have hp := Real.log_pos hq
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (d.mesh.z d.mesh.N * jetHeight d G / Real.log q.val))
  have hN₀ : 0 < N := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hN : 0 < (N:ℝ))
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (N:ℝ) hq
  let prec := Fintype.card L + N + C
  let root := prec + (e+1)
  have hbig : (N:ℝ) ≤ (q.val:ℝ)^(root-prec) := by
    simp only [root,Nat.add_sub_cancel_left]
    exact he.le.trans (pow_le_pow_right₀ hq.le (Nat.le_succ _))
  refine ⟨r * q.val^prec,⟨(mul_pos hr (pow_pos q.property.pos prec)).ne'⟩,dvd_mul_right _ _,
    ⟨N,prec,root,hN₀,by unfold prec; omega,by unfold root; omega,?_,dvd_mul_left _ _⟩,
    Nat.le_add_left _ _,mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.le_add_left _ _))⟩
  change _ ≤ Erdos366.Rho.top q N prec root
  rw [Erdos366.Rho.top,min_eq_left hbig]
  exact (div_le_iff₀ hp).mp ((le_max_right _ _).trans hN.le)

omit [IsGalois ℚ E] in
theorem floors (q : ∀ G : ℕ, Plan d G) (hg : geometry d q) :
    ∀ᶠ G : ℕ in atTop, ∀ i, 0 ≤ (q G).floor i := by
  obtain ⟨C,_,_,h⟩ := hg.1
  have big (r : ℝ) : ∀ᶠ G : ℕ in atTop, r < (G:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop r)
  filter_upwards [h,big C,big 1] with g h0 hc h1
  intro i
  have hs := (abs_le.mp (h0.2.2.2.2 i)).1
  have ht : C*g ≤ (g:ℝ)^6 := calc
    C*g ≤ (g:ℝ)^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hc.le (by positivity)
    _ ≤ (g:ℝ)^6 := pow_le_pow_right₀ h1.le (by decide : 2 ≤ 6)
  linarith only [hs,ht]

end
end Erdos366.Skeleton.Neutral
