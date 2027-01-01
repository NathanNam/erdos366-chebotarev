import CostChart
import CostOrbit
import CostReverseSharp

/-! A bound on a single test gives a quantitative lower bound for
the local balance over all places above a rational prime. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}

namespace Cost
open Real
variable {Z u x y : E} {a m : ℕ} {T : Family E} {r₁ r₃ : ℝ}

theorem weighted_net (hn : Nonrational x y) (h1 : 0≤r₁) (h3 : 0≤r₃)
    (h : ∀ v : PPlace E p.val, 0 < net (T p v) →
      ((T p v).f.form=1 ∨ (T p v).f.form=3) ∧
      net (T p v) ≤ (if (T p v).f.form=1 then r₁ else r₃)*contactAt (T p v).f p v x y) :
    netAt T p ≤ r₁ * partAt 1 x y p + r₃ * partAt 3 x y p := by
  let R := fun f : Flag => if f.form=1 then r₁ else if f.form=3 then r₃ else 0
  have hh (v : PPlace E p.val) :
      net (T p v) ≤ ∑ f ∈ shortList, R f * contactAt f p v x y := by
    have pos (f : Flag) (_ : f ∈ shortList) : 0 ≤ R f * contactAt f p v x y :=
      mul_nonneg (by unfold R; split_ifs <;> first | assumption | exact le_rfl)
        (contact_nonneg f hn p v)
    rcases le_or_gt (net (T p v)) 0 with hl|hg
    · exact hl.trans (sum_nonneg pos)
    obtain ⟨hf,he⟩ := h v hg
    obtain ⟨g,hg',hs⟩ := shortList_mem (T p v).f ((below_cutoff_iff _).mpr (by omega))
    have heq : g.form = (T p v).f.form := by
      rcases same_sign hs with ⟨hi,hj⟩|⟨hi,hj⟩ <;> simp [Flag.form,hi,hj]
    have eq : R g = if (T p v).f.form=1 then r₁ else r₃ := by
      unfold R
      rw [heq]
      split_ifs <;> first | rfl | omega
    apply le_trans _ (single_le_sum pos hg')
    rwa [eq,same_contact hs]
  have he : r₁ * partAt 1 x y p + r₃ * partAt 3 x y p =
      ∑ f ∈ shortList, R f * detAt f x y p := by
    rw [partAt,partAt,mul_sum,mul_sum,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro f _
    by_cases hf : f.form = 1
    · simp [R,hf]
    · simp [R,hf,ite_mul]
  rw [he]
  simp only [detAt,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro v _
  have h' := mul_le_mul_of_nonneg_left (hh v) (Place.weight_pos v.place).le
  rw [mul_sum] at h'
  exact h'.trans_eq (sum_congr rfl (fun _ _ => mul_left_comm ..))

theorem profitable {v : PPlace E p.val} {t : Test p}
    (ha : 0<a) (hp : 5 ≤ p.val) (hm : 3 ≤ a.factorization p.val)
    (he : p.val ∉ sevenA) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (ht : Fits t (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u)))
    (hg : 0 < net t) :
    (t.f.form=1 ∨ t.f.form=3) ∧ JetOrder (prism p) t.s (a.factorization p.val) ∧
    contactAt t.f p v (1-u) (Z-Z^2*u) = (a.factorization p.val:ℝ)*log p.val := by
  have hg' : Cprime p < net t := by rwa [Cprime_tail hp]
  have hlow := lt_of_not_ge (fun hh => hg'.not_ge (zero_ceiling ht (.inr hh)))
  have hf : t.f.form=1 ∨ t.f.form=3 := by
    rcases shortFlag _ hlow with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    have hd := (p.prop.dvd_iff_one_le_factorization ha.ne').mpr (by omega : 1 ≤ a.factorization p.val)
    exact (he ((seven_gain_sides (b:=a-1) (by omega) hz hu hn v ht h hg').1 hd)).elim
  have hmixed := local_mixed hn ht t.f (by rw [sameLine,mul_comm])
  have hc := pos_of_mul_pos_right (by linarith only [hmixed,hg'] :
    0 < rate t.f * contactAt t.f p v (1-u) (Z-Z^2*u)) (rate_pos _).le
  exact ⟨hf,contact_order ha hp hm hz hu hn hf ht hc⟩

theorem balance_bound {d₁ d₃ : ℝ}
    (ha : 2^60 ≤ a) (hp : 5 ≤ p.val) (hm : 3 ≤ a.factorization p.val)
    (he : p.val ∉ sevenA) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (ht : ∀ v : PPlace E p.val, Fits (T p v) (atPlace p v (1-u)) (atPlace p v (Z-Z^2*u)))
    (h1 : d₁ ≤ 0.41021*a.factorization p.val) (h3 : d₃ ≤ 0.19961*a.factorization p.val)
    (h : ∀ t : Test p, (t.f.form=1 ∨ t.f.form=3) → JetOrder (prism p) t.s (a.factorization p.val) →
      0 ≤ t.w → t.middle=false →
      net t ≤ (rate t.f*a.factorization p.val - (if t.f.form=1 then d₁ else d₃))*log p.val) :
    (d₁+d₃)/8*log p.val ≤ localBalance (1-u) (Z-Z^2*u) T p := by
  let m := (a.factorization p.val:ℝ)
  have hm' : (3:ℝ) ≤ m := by unfold m; exact_mod_cast hm
  have hm0 : 0 < m := by linarith
  let r₁ := (0.41021*m-d₁)/m
  let r₃ := (0.19961*m-d₃)/m
  have hw := weighted_net (T:=T) (p:=p) hn
    (show 0≤r₁ from div_nonneg (sub_nonneg.mpr h1) hm0.le)
    (show 0≤r₃ from div_nonneg (sub_nonneg.mpr h3) hm0.le) (by
      intro v hv
      obtain ⟨hf,hj,he'⟩ := profitable (by omega) hp hm he hz hu hn (ht v) hv
      have hmid : (T p v).middle=false := by
        by_contra! h'
        have k := (ht v).2.2 (by simpa using h')
        omega
      refine ⟨hf,?_⟩
      apply le_trans (h _ hf hj (ht v).2.1 hmid)
      rw [he',← mul_assoc]
      have e : (if (T p v).f.form=1 then r₁ else r₃)*m =
          rate (T p v).f*m-(if (T p v).f.form=1 then d₁ else d₃) := by
        rcases hf with hf|hf <;> simp [r₁,r₃,rate,hf,div_mul_cancel₀ _ hm0.ne']
      exact (congrArg (· * log p.val) e.symm).le)
  obtain ⟨h₁,h₃⟩ := cost_orbit ha hz hu hn hp
  rw [h₁,h₃] at hw
  rw [localBalance,residual,h₁,h₃,Cprime_tail hp,cost_good_height hz hu (by omega)]
  have hmul (b d : ℝ) : (b*m-d)/m * (m/8*log p.val) = (b*m-d)/8*log p.val := by
    field_simp
  unfold r₁ r₃ at hw
  change _ ≤ _ * (m/8*log p.val) + _ * (m/8*log p.val) at hw
  rw [hmul,hmul] at hw
  unfold m at hw
  linarith only [hw]

end Cost
end
end Global366

#print axioms Global366.Cost.profitable
#print axioms Global366.Cost.balance_bound
