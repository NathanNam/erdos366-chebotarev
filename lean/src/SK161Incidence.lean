import SK160End
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

theorem old_contains_prime (κ : ℝ) (hk : 0 < κ) (I J : Band) (u : ℝ)
    (hu : u ∈ Set.Icc (1/I.hi) (1/I.lo)) (p : Nat.Primes)
    (hp : (p.val:ℝ) ∈ Set.Icc (J.lo*u/κ) (J.hi*u/κ)) : p ∈ meets κ I J := by
  have hh : (p.val:ℝ) ≤ J.hi / (κ * I.lo) := by
    refine hp.2.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu.2 J.hi_pos.le) hk.le).trans_eq ?_)
    ring
  have hl : J.lo / (κ * I.hi) ≤ (p.val:ℝ) := by
    refine le_trans ?_ (le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu.1 J.pos.le) hk.le) hp.1)
    exact le_of_eq (by ring)
  have he : κ * (p.val:ℝ) * I.lo ≤ J.hi ∧ J.lo ≤ κ * p.val * I.hi := by
    constructor
    · exact le_trans (le_of_eq (by ring)) ((le_div_iff₀ (mul_pos hk I.pos)).mp hh)
    · exact ((div_le_iff₀ (mul_pos hk I.hi_pos)).mp hl).trans_eq (by ring)
  refine mem_biUnion.mpr ⟨p.val,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hh)),?_⟩
  rw [dite_eq_left p.property,ite_eq_left he]
  exact mem_singleton_self _

/-- Fixed current endpoints place every moving old observation in the
effective Chebotarev range simultaneously. -/
theorem old_clearance (q : ∀ G : ℕ, Plan d G) (hg : geometry d q) :
    ∀ᶠ G : ℕ in atTop, ∀ i : ↥d.positiveMass, ∀ z ∈ (q G).current i,
      ∀ α, ∀ w ∈ (q G).old α, w.1 = z.1 →
      ∀ u ∈ Set.Icc (1/z.2.2.hi) (1/z.2.2.lo),
        Real.exp ((G:ℝ)/2) ≤ w.2.2.lo*u/(q G).κ₀ := by
  obtain ⟨C,k,_,h⟩ := hg.1
  obtain ⟨N,hN⟩ := h.exists
  have ht : Tendsto (fun G : ℕ => Real.exp ((G:ℝ)/2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ)<2))
  have hb : ∀ᶠ G : ℕ in atTop, ∀ i : ↥d.positiveMass, ∀ z ∈ (q N).current i,
      share d z.1 * z.2.2.hi ≤ Real.exp ((G:ℝ)/2) :=
    eventually_all.mpr fun i => (eventually_all_finset _).mpr fun z _ =>
      ht.eventually (eventually_ge_atTop _)
  filter_upwards [h,hb] with G hG hB
  intro i z hz α w hw he u hu
  have hk := (q G).pos
  have hs : 0 < share d z.1 := by unfold share; positivity
  have ho := (hG.2.1.2 α w hw).1
  rw [he] at ho
  have hm := hB i z (fixedMarker d hG.1 hN.1 hz)
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu.1 w.2.2.pos.le) hk.le)
  rw [le_div_iff₀ hk,mul_one_div,le_div_iff₀ z.2.2.hi_pos]
  apply (mul_le_mul_iff_right₀ hs).mp
  calc
    _ = (q G).κ₀ * (Real.exp ((G:ℝ)/2) * (share d z.1 * z.2.2.hi)) := by ring
    _ ≤ (q G).κ₀ * (Real.exp ((G:ℝ)/2) * Real.exp ((G:ℝ)/2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le) hk.le
    _ ≤ _ := by rw [← Real.exp_add,add_halves]; exact ho.le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_contains_prime
#print axioms Erdos366.Skeleton.Neutral.old_clearance
