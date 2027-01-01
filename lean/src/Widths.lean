import Alphabets

namespace Erdos366.WidthRange
open Real NumberField Module Filter Erdos366.BatchGate Erdos366.MomentProof
open Erdos366.LeafScale
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

/-- A₁ = x d₀, A₂ = y d₀ in the notation of the preprint. -/
def x (d₀ p G : ℕ) := ⌊((G:ℝ)^100 / log p) / d₀⌋₊
def y (d₀ G : ℕ) := ⌊(G:ℝ)^99 / d₀⌋₊
def reserved (S : Finset ℕ) (e d₀ p G j : ℕ) :=
  width (sourceH S p d₀ (x d₀ p G) (y d₀ G) j) p (batch G) (digits e d₀ G)

variable {p : ℕ → ℕ} {d₀ e : ℕ}

theorem domain (hd : 0 < d₀) (hp : ∀ᶠ G : ℕ in atTop, (p G).Prime)
    (ht : Tendsto (fun G : ℕ => log (p G) / (log (G:ℝ))^3) atTop (𝓝 1)) :
    ∀ᶠ G : ℕ in atTop, 1 ≤ (G:ℝ) ∧ 0 < log (p G) ∧ log (p G) ≤ (G:ℝ)^99 ∧
      (G:ℝ) ≤ ((G:ℝ)^100 / log (p G)) / d₀ ∧ (G:ℝ) ≤ (G:ℝ)^99 / d₀ := by
  filter_upwards [hp,ht.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*(d₀:ℝ)))] with G prime ub Gd
  have d : 1 ≤ (d₀:ℝ) := by exact_mod_cast hd
  have g : 1 < (G:ℝ) := by linarith
  have lp := Real.log_pos (show 1 < (p G : ℝ) by exact_mod_cast prime.one_lt)
  have lg := Real.log_pos g
  have le : (d₀:ℝ) * log (p G) ≤ (G:ℝ)^99 := by
    calc
      _ ≤ (d₀:ℝ) * (2 * (log G)^3) :=
        mul_le_mul_of_nonneg_left ((div_lt_iff₀ (by positivity : 0 < (log G)^3)).mp ub).le
          (Nat.cast_nonneg _)
      _ = (2*(d₀:ℝ)) * (log G)^3 := by ring
      _ ≤ (G:ℝ) * (G:ℝ)^3 :=
        mul_le_mul Gd (pow_le_pow_left₀ lg.le (Real.log_le_self (Nat.cast_nonneg G)) _) (by positivity) (by positivity)
      _ = (G:ℝ)^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ g.le (by decide)
  refine ⟨g.le,lp,(le_mul_of_one_le_left lp.le d).trans le,?_,?_⟩
  · rw [le_div_iff₀ (by positivity),le_div_iff₀ lp,mul_assoc,pow_succ' (G:ℝ) 99]
    exact mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)
  · rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ (G:ℝ)*G := mul_le_mul_of_nonneg_left (by linarith : (d₀:ℝ) ≤ G) (by positivity)
      _ = (G:ℝ)^2 := by ring
      _ ≤ _ := pow_le_pow_right₀ g.le (by decide)

theorem rounding {a : ℕ → ℝ} (d₀ : ℕ)
    (h : ∀ᶠ G : ℕ in atTop, (G:ℝ) ≤ a G / d₀) :
    Tendsto (fun G : ℕ => ((⌊a G / d₀⌋₊ * d₀ : ℕ) : ℝ) / a G) atTop (𝓝 1) := by
  have ht : Tendsto (fun G : ℕ => a G / d₀) atTop atTop :=
    tendsto_atTop_mono' atTop h tendsto_natCast_atTop_atTop
  refine (tendsto_nat_floor_div_atTop.comp ht).congr' (Eventually.of_forall fun G : ℕ => ?_)
  dsimp
  rw [Nat.cast_mul,div_div_eq_mul_div]

theorem rounded_sizes (hd : 0 < d₀) (hp : ∀ᶠ G : ℕ in atTop, (p G).Prime)
    (ht : Tendsto (fun G : ℕ => log (p G) / (log (G:ℝ))^3) atTop (𝓝 1)) :
    Tendsto (fun G : ℕ => ((x d₀ (p G) G * d₀ : ℕ) : ℝ) / ((G:ℝ)^100 / log (p G))) atTop (𝓝 1) ∧
    Tendsto (fun G : ℕ => ((y d₀ G * d₀ : ℕ) : ℝ) / (G:ℝ)^99) atTop (𝓝 1) ∧
    ∀ᶠ G : ℕ in atTop, G ≤ x d₀ (p G) G ∧ G ≤ y d₀ G := by
  have h := domain hd hp ht
  exact ⟨rounding (a := fun G : ℕ => (G:ℝ)^100 / log (p G)) d₀ (h.mono fun _ w => w.2.2.2.1),
    rounding (a := fun G : ℕ => (G:ℝ)^99) d₀ (h.mono fun _ w => w.2.2.2.2),
    h.mono fun _ w => ⟨Nat.le_floor w.2.2.2.1,Nat.le_floor w.2.2.2.2⟩⟩

theorem expansion {S : Finset ℕ} (hs : PrimeSet S) {p G j : ℕ}
    (hp : 0 < p) (hj : j ≤ x d₀ p G) :
    reserved S e d₀ p G j =
      ((x d₀ p G * d₀ : ℕ):ℝ) * log p +
      ((y d₀ G * d₀ : ℕ):ℝ) * log (baseProduct S) +
      ((digits e d₀ G:ℝ) / batch G) * log p -
      (j:ℝ) * ((d₀:ℝ) * log p) := by
  have hb : 0 < baseProduct S := Finset.prod_pos fun q hq => (hs q hq).pos
  unfold reserved width sourceH
  rw [Finset.prod_pow]
  change log ((↑(_ * baseProduct S ^ (y d₀ G * d₀) : ℕ)):ℝ) + _ = _
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,log_mul (by positivity) (by positivity),
      log_pow,log_pow,Nat.cast_sub (Nat.mul_le_mul_right d₀ hj),Nat.cast_mul j]
  ring

/-- Initial width W₀ has precisely the source scale. -/
theorem initial (S : Finset ℕ) (hs : PrimeSet S) (he : 0 < e) (hd : 0 < d₀)
    (hp : ∀ᶠ G : ℕ in atTop, (p G).Prime)
    (ht : Tendsto (fun G : ℕ => log (p G) / (log (G:ℝ))^3) atTop (𝓝 1)) :
    Tendsto (fun G : ℕ => reserved S e d₀ (p G) G 0 / (G:ℝ)^100) atTop (𝓝 1) := by
  obtain ⟨hx,hy,_⟩ := rounded_sizes hd hp ht
  have ha : Tendsto (fun G : ℕ => log (p G)/(G:ℝ)^100) atTop (𝓝 0) := by
    have upp : Tendsto (fun G : ℕ => (1:ℝ)/G) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upp ?_ ?_
    · exact Eventually.of_forall fun G => div_nonneg (Real.log_natCast_nonneg _) (by positivity)
    · filter_upwards [domain hd hp ht] with G h
      have pos : 0 < (G:ℝ) := zero_lt_one.trans_le h.1
      rw [div_le_div_iff₀ (by positivity) pos, one_mul,pow_succ (G:ℝ) 99]
      exact mul_le_mul_of_nonneg_right h.2.2.1 pos.le
  have hb : Tendsto (fun G : ℕ => (((y d₀ G * d₀:ℕ):ℝ) / (G:ℝ)^99 *
      log (baseProduct S)) / G) atTop (𝓝 0) :=
    (hy.mul_const _).div_atTop tendsto_natCast_atTop_atTop
  have hc := (digits_ratio he hd).mul ha
  rw [mul_zero] at hc
  have all := (hx.add hb).add hc
  rw [add_zero,add_zero] at all
  refine all.congr' ?_
  filter_upwards [hp] with G h
  rw [expansion hs h.pos (Nat.zero_le _),Nat.cast_zero,zero_mul,sub_zero,
    div_div_eq_mul_div,pow_succ (G:ℝ) 99]
  ring

open Erdos366.CellGate Erdos366.RingGate

variable (E : Type) [Field E] [NumberField E]

/-- The matrices here remain fixed across the entire integer reserve. -/
def FullRange {β : Type} (S : Finset ℕ) (c : β → ℝ) (d₀ p G : ℕ) (hb : 0 < batch G) :=
  let s := Places E (insert p S)
  let b := batch G
  let d := digits (finrank ℚ E) d₀ G
  ∃ (δ : 𝓞 E) (h : ∀ v ∈ s, OneStep v δ),
    Prepared (actual s hb δ h) ∧
    ∃ M : β → Matrix (Fin b) (Fin b) (𝓞 E),
      (∀ l i j (σ : E →+* ℂ), log (max 1 ‖σ (M l i j)‖) ≤ 3*(log G)^3) ∧
      ∀ j : ℕ, j ≤ G →
        let H := sourceH S p d₀ (x d₀ p G) (y d₀ G) j
        ∃ (L : β → Set (Fin b → 𝓞 E)) (n : β → ↥s → ℕ),
          (∀ l v, (n l v : ℝ) = c l * lengths s H p b d v) ∧
          Labels (actual s hb δ h) M L n ∧
          ∀ l, LogPrices E (c l * reserved S (finrank ℚ E) d₀ p G j) (log G) (L l)

variable [IsTotallyComplex E] [IsGalois ℚ E]

/-- The source's width range and initial scale, using the very same
prime, digit count and width-independent matrices as in source_alphabets. -/
theorem reserve_alphabets {β : Type} [Finite β] (S : Finset ℕ) (hs : PrimeSet S)
    {c : β → ℝ} {a : β → ℕ} (hd : 0 < d₀)
    (hc : ∀ l, 0 < c l) (hc' : ∀ l, c l ≤ 1) (ha : ∀ l, c l*d₀ = (a l:ℝ)) :
    ∃ p : ℕ → ℕ, Tendsto (fun G => log (p G) / (log (G:ℝ))^3) atTop (𝓝 1) ∧
    Tendsto (fun G => (digits (finrank ℚ E) d₀ G:ℝ) / batch G) atTop
      (𝓝 (1 / (4*(finrank ℚ E:ℝ)))) ∧
    Tendsto (fun G => ((x d₀ (p G) G * d₀ : ℕ) : ℝ) / ((G:ℝ)^100 / log (p G))) atTop (𝓝 1) ∧
    Tendsto (fun G : ℕ => ((y d₀ G * d₀ : ℕ) : ℝ) / (G:ℝ)^99) atTop (𝓝 1) ∧
    Tendsto (fun G => reserved S (finrank ℚ E) d₀ (p G) G 0 / (G:ℝ)^100) atTop (𝓝 1) ∧
    ∀ A : ℝ, ∀ᶠ G in atTop, (p G).Prime ∧ p G ∉ S ∧ Split E (p G) ∧
      3*bump (log G) ≤ (G:ℝ)^(-A) ∧
      0 < digits (finrank ℚ E) d₀ G ∧ d₀ ∣ digits (finrank ℚ E) d₀ G ∧
      0 < G ∧ G ≤ x d₀ (p G) G ∧ G ≤ y d₀ G ∧
      (∀ j ≤ G, reserved S (finrank ℚ E) d₀ (p G) G j =
        reserved S (finrank ℚ E) d₀ (p G) G 0 - (j:ℝ) * ((d₀:ℝ) * log (p G))) ∧
      ∃ hb : 0 < batch G, FullRange E S c d₀ (p G) G hb := by
  obtain ⟨p,ht,hD,all⟩ := source_alphabets E S hs hd hc hc' ha
  have hp := (all 1).mono fun _ h => h.1
  have he : 0 < finrank ℚ E := finrank_pos
  obtain ⟨hx,hy,hxy⟩ := rounded_sizes hd hp ht
  refine ⟨p,ht,hD,hx,hy,initial S hs he hd hp ht,fun A => ?_⟩
  filter_upwards [all A,hxy,eventually_gt_atTop (0:ℕ),
      eventually_high he hd zero_lt_one le_rfl ht] with G h hG Gpos hdig
  obtain ⟨prime,out,split,err,hb,α⟩ := h
  obtain ⟨δ,one,prep,M,bound,labels⟩ := α
  refine ⟨prime,out,split,err,hdig.1,hdig.2.1,Gpos,hG.1,hG.2,?_,hb,δ,one,prep,M,bound,
    fun j hj => labels _ _ j (hj.trans hG.1)⟩
  intro j hj
  rw [expansion hs prime.pos (hj.trans hG.1),expansion hs prime.pos (Nat.zero_le _),
    Nat.cast_zero,zero_mul,sub_zero]

end
end Erdos366.WidthRange
