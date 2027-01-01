import Weighted
import ScaleProof
import LeafScale
import LetterBounds

namespace Erdos366.MomentProof
open Real NumberField Module Erdos366.CellGate Filter
open OAI.NumberTheory.Transcendence.Arith Erdos366.RingGate Erdos366.BatchGate
open Erdos366.LeafScale Erdos366.CollisionGate
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

theorem width_multiple {a r d d₀ : ℕ} {c : ℝ} (ha : c*d₀ = a) (hr : (r:ℝ) = c*d)
    (U p b : ℕ) :
    width (U^a) p b r = c * width (U^d₀) p b d := by
  simp only [width,Nat.cast_pow,Real.log_pow,hr,← ha]
  ring

theorem length_multiple {E : Type} [Field E] [NumberField E] {a r d d₀ : ℕ} {c : ℝ}
    (ha : c*d₀ = a) (hr : (r:ℝ) = c*d) (s : Finset (FinPlace E)) (U p b : ℕ) (v : ↥s) :
    (lengths s (U^a) p b r v : ℝ) = c * lengths s (U^d₀) p b d v := by
  simp only [lengths,power,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.cast_add,Nat.cast_mul,apply_ite ((↑) : ℕ → ℝ),Nat.cast_zero,hr,← ha]
  split <;> ring

theorem supported_pow {A p U : ℕ} (h : Supported A p U) (a : ℕ) : Supported A p (U^a) := by
  obtain ⟨hu,n,dv⟩ := h
  exact ⟨pow_pos hu _,n*a,by rw [pow_mul]; exact pow_dvd_pow_of_dvd dv _⟩

theorem width_root {A p : ℕ} (hA : 0 < A) (hp : 0 < p) (x y : ℕ) :
    Supported A p (p^x * A^y) := by
  refine ⟨by positivity,x+y,?_⟩
  rw [mul_comm A p, mul_pow]
  exact mul_dvd_mul (pow_dvd_pow _ (Nat.le_add_right x y)) (pow_dvd_pow _ (Nat.le_add_left y x))

theorem width_identity (A p x y j d₀ : ℕ) :
    (p^(x-j) * A^y)^d₀ = p^(x*d₀-j*d₀) * A^(y*d₀) := by
  rw [mul_pow,← pow_mul,← pow_mul,Nat.sub_mul]

theorem scale_product {x : ℝ} {p : ℕ} {g : ℝ} (hg : 100 ≤ g) (hx : 0 < x)
    (hp : 0 < p) (h : log x ≤ g^2) (lp : log p ≤ 2*g^3) :
    p*x ≤ exp (3*g^3) := by
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) hx.ne']
  nlinarith [mul_nonneg (show 0 ≤ g-1 by linarith) (sq_nonneg g)]

variable {E : Type} [Field E] [NumberField E]

theorem ceiling_price {K w R : ℝ} (hk : 1 < K) (hm : ∀ σ : E →+* ℂ, mass σ ≤ K)
    {b p H : ℕ} (r : ℕ) (g : ℝ) (hg : 100 ≤ g)
    (hp : 0 < p) (hh : 0 < H) (h : log (2*K) ≤ g^2) (lp : log p ≤ 2*g^3)
    (hR : R ≤ p) (hw : w = width H p b r) (σ : E →+* ℂ) :
    ceilingAt p H R σ ≤ exp (w + 3*g^3) := by
  have k : 0 < K := by linarith
  have pp : (1:ℝ) ≤ p := by exact_mod_cast hp
  have first : R ≤ (p:ℝ)*K := hR.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hk.le)
  have second : K ≤ (p:ℝ)*K := le_mul_of_one_le_left k.le pp
  have hw' : log H ≤ w := by
    rw [hw,width]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (log_natCast_nonneg _))
  refine (Erdos366.LetterPrice.coordinate hk hm p H R σ).trans ?_
  rw [max_eq_right first,exp_add]
  exact mul_le_mul ((log_le_iff_le_exp (by positivity)).mp hw')
    (le_trans (by linarith : (p:ℝ)*K + K ≤ p*(2*K))
      (scale_product hg (by positivity) hp h lp)) (by positivity) (exp_pos _).le

theorem ball_price {b p H : ℕ} (hb : 0 < b) (hh : 0 < H) (r : ℕ) (g : ℝ) :
    ((H:ℝ) * ball E b p r g * exp (2*bump g))^2 =
      ((b:ℝ)*finrank ℚ E) *
        exp (width H p b r + (logRoot E - log (2*π*exp 1))/2 + 3*bump g)^2 := by
  have he : 0 < (finrank ℚ E:ℝ) := by exact_mod_cast (finrank_pos : 0 < finrank ℚ E)
  unfold ball
  apply Real.log_injOn_pos
  · exact Set.mem_Ioi.mpr (by positivity)
  · exact Set.mem_Ioi.mpr (by positivity)
  rw [log_pow,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_exp,log_exp,log_mul (by positivity) (by positivity),
      log_mul (by positivity) he.ne',log_pow,log_exp]
  unfold offset width starWidth
  push_cast
  ring

theorem separation_radius {p n : ℕ} {R : ℝ} (hn : 0 < n) (hp : 0 < p)
    (hs : (2*R)^n < p) : R ≤ p := by
  have pp : (1:ℝ) ≤ p := by exact_mod_cast hp
  by_contra! gt
  have a : 1 ≤ 2*R := by linarith
  have b := pow_le_pow_right₀ a (show 1 ≤ n from hn)
  rw [pow_one] at b
  linarith

/-- The source statements expressed as upper bounds before taking logarithms.
The second moment is multiplied by the alphabet size and by eb. -/
def Prices (b : ℕ) (w g : ℝ) (L : Set (Fin b → 𝓞 E)) :=
  0 < Nat.card ↥L ∧
  log (Nat.card ↥L) = (b:ℝ)*finrank ℚ E*w ∧
  (∀ x ∈ L, ∀ i σ, ‖(σ : E →+* ℂ) (x i)‖ ≤ exp (w+3*g^3)) ∧
  ∀ _ : Fintype ↥L, (∑ x : ↥L, energy x.val) ≤
    (Nat.card ↥L:ℝ) * (((b:ℝ)*finrank ℚ E) *
      exp (w + (logRoot E - log (2*π*exp 1))/2 + 3*bump g)^2)

theorem price_le {K : ℝ} (hk : 1 < K) (hm : ∀ σ : E →+* ℂ, mass σ ≤ K)
    {b p H N : ℕ} (hb : 0 < b) (hp : 0 < p) (hh : 0 < H)
    (cost : ∀ q : ℕ, boxCost E b q ≤ (b:ℝ)*(q:ℝ)^2*K^2)
    (r : ℕ) (g : ℝ) (hg : 100 ≤ g) (h : log (2*K) ≤ g^2) (lp : log p ≤ 2*g^3)
    (cap : ball E b p r g ≤ p)
    (scale : √(b:ℝ) * K ≤ ball E b p r g * bump g)
    (L : Set (Fin b → 𝓞 E))
    (bo : Bounds E H p b r N (ball E b p r g) L)
    (sz : log (Nat.card ↥L) = (b:ℝ)*finrank ℤ (𝓞 E)*width H p b r)
    (en : ∀ _ : Fintype ↥L, (∑ x : ↥L, energy x.val) ≤ (total E H p b r:ℝ) *
       limitSq E p b H (ball E b p r g) (4 * log p)) :
    Prices b (width H p b r) g L := by
  rw [RingOfIntegers.rank] at sz
  refine ⟨?_,sz,fun x hx i σ =>
    (bo.2.1 x hx i σ).trans (ceiling_price hk hm r g hg hp hh h lp cap rfl σ),?_⟩
  · rw [bo.1]
    unfold Erdos366.BatchGate.total
    positivity
  · intro f
    refine (en f).trans ?_
    rw [bo.1, ← ball_price hb hh]
    exact mul_le_mul_of_nonneg_left (Erdos366.LetterPrice.error hk cost hb hp
      (bump_range g).1 scale) (by positivity)

theorem log2_top : Tendsto (fun G : ℕ => (log G)^2) atTop atTop :=
  (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp log_top

variable (E) [IsTotallyComplex E]

theorem family {β : Type} [Finite β] {c : β → ℝ} {a : β → ℕ} {d₀ : ℕ}
    (h₀ : 0 < d₀) (hc : ∀ l, 0 < c l) (hc' : ∀ l, c l ≤ 1)
    (ha : ∀ l, c l*d₀ = (a l:ℝ)) {p : ℕ → ℕ}
    (good : ∀ᶠ G in atTop, 0 < p G)
    (hp : Tendsto (fun G => log (p G) / (log G)^3) atTop (𝓝 1))
    {C K : ℝ} (hC : 0 < C) (hK : 0 < K) :
    ∀ᶠ G : ℕ in atTop, ∃ r : β → ℕ, ∀ l,
      r l ≤ batch G ∧
      (r l:ℝ) = c l * (digits (finrank ℚ E) d₀ G:ℝ) ∧
      Scales E C (batch G) (p G) (r l)
        (ball E (batch G) (p G) (r l) (log G)) (bump (log G)) (4*log (p G)) ∧
      √(batch G:ℝ)*K ≤ ball E (batch G) (p G) (r l) (log G) * bump (log G) := by
  have he : 0 < finrank ℚ E := finrank_pos
  filter_upwards [good,log_top.eventually (eventually_ge_atTop 100),
    log2_top.eventually (eventually_ge_atTop (log (finrank ℚ E))),
    log2_top.eventually (eventually_ge_atTop
      (log 2 + log (finrank ℚ E) + log C + log (√2) - offset E + 1)),
    log2_top.eventually (eventually_ge_atTop (log K - offset E)),
    log2_top.eventually (eventually_ge_atTop (2*(log 2+offset E+2))),
    eventually_all.mpr (fun l => integral_leaf he h₀ (hc l) (hc' l) (ha l) hp)]
      with G pos hg ed cc kk oo leaf
  choose r hr using leaf
  refine ⟨r,fun l => ?_⟩
  obtain ⟨_,le,eq,lo,hi,lp⟩ := hr l
  exact ⟨le,eq,source_scales E _ _ hC hK hg rfl pos ed cc kk
    (by linarith only [oo]) lp lo hi⟩

/-- One matrix family for all widths. The lengths are the actual exponents
in the local quotient rings. A supported root U gives H₀ = U^d₀. -/
def AlphabetAt {β : Type} (S : Finset ℕ) (c : β → ℝ)
    (d₀ b p d : ℕ) (g : ℝ) (hb : 0 < b) :=
  let s := Places E (insert p S)
  ∃ (δ : 𝓞 E) (h : ∀ v ∈ s, OneStep v δ),
    (∀ σ : E →+* ℂ, ‖σ δ‖ ≤ (((∏ q ∈ insert p S, q^2) / 2 : ℕ) : ℝ) * mass σ) ∧
    Prepared (actual s hb δ h) ∧
    ∃ M : β → Matrix (Fin b) (Fin b) (𝓞 E),
      (∀ l i j (σ : E →+* ℂ), ‖σ (M l i j)‖ ≤ exp (3*g^3)) ∧
      ∀ U : ℕ, Supported (baseProduct S) p U →
        ∃ (L : β → Set (Fin b → 𝓞 E)) (n : β → ↥s → ℕ),
          (∀ l v, (n l v : ℝ) = c l * lengths s (U^d₀) p b d v) ∧
          Labels (actual s hb δ h) M L n ∧
          ∀ l, Prices b (c l * width (U^d₀) p b d) g (L l)

/-- The alphabet assertion, in uniform squared form, for every supported
width and all sufficiently large natural G. No prime-supply hypothesis. -/
theorem alphabets [IsGalois ℚ E] {β : Type} [Finite β] (S : Finset ℕ) (hs : PrimeSet S)
    {c : β → ℝ} {a : β → ℕ} {d₀ : ℕ} (h₀ : 0 < d₀)
    (hc : ∀ l, 0 < c l) (hc' : ∀ l, c l ≤ 1) (ha : ∀ l, c l*d₀ = (a l:ℝ)) :
    ∃ p : ℕ → ℕ, Tendsto (fun G => log (p G) / (log (G:ℝ))^3) atTop (𝓝 1) ∧
    ∀ᶠ G in atTop, (p G).Prime ∧ p G ∉ S ∧ Split E (p G) ∧
      ∃ hb : 0 < batch G, AlphabetAt E S c d₀ (batch G) (p G)
        (digits (finrank ℚ E) d₀ G) (log G) hb := by
  obtain ⟨p,good,asym⟩ := source_prime E S
  obtain ⟨K,hK,hm,cost⟩ := Erdos366.LetterPrice.field_constant E
  obtain ⟨C,hC,sys⟩ := cell_system E
  have pos : 0 < K := by linarith
  have fam := family E h₀ hc hc' ha (p := p) (good.mono fun _ h => h.1.pos) asym hC.1 pos
  refine ⟨p,asym,?_⟩
  filter_upwards [good,fam,log_top.eventually (eventually_ge_atTop 100),
    log2_top.eventually (eventually_ge_atTop (log (2*K))),
    log2_top.eventually (eventually_ge_atTop (log ((baseProduct S:ℝ)*K))),
    asym.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num))]
      with G goodG famG hg h2 hAlog lim
  have lp : log (p G) ≤ 2*(log G)^3 :=
    ((div_lt_iff₀ (show 0 < (log G)^3 by positivity)).mp lim).le
  have hp := goodG.1
  have : Fact (p G).Prime := ⟨hp⟩
  have hb : 0 < batch G := by exact_mod_cast batch_pos G
  have hA : 0 < baseProduct S := Finset.prod_pos fun q hq => (hs q hq).pos
  obtain ⟨r,hr⟩ := famG
  let R := fun l => ball E (batch G) (p G) (r l) (log G)
  obtain ⟨N,_,δ,h,size,prep,M,mb,f⟩ :=
    sys hb S hs goodG.2.1 goodG.2.2 r R (fun _ => bump (log G))
      (fun _ => 4*log (p G)) (fun l => (hr l).1) (fun l => (hr l).2.2.1)
  refine ⟨hp,goodG.2.1,goodG.2.2,hb,δ,h,size,prep,M,?_,?_⟩
  · intro l i j σ
    refine (Erdos366.LetterPrice.matrix hK hm (mb l) i j σ).trans ?_
    rw [mul_comm (baseProduct S:ℝ),mul_assoc]
    exact scale_product hg (by positivity) hp.pos hAlog lp
  intro U su
  obtain ⟨L,lab,hL⟩ := f (fun l => U^(a l)) (fun l => supported_pow su _)
  let s := Places E (insert (p G) S)
  refine ⟨L,fun l => lengths s (U^(a l)) (p G) (batch G) (r l),
    fun l v => length_multiple (ha l) (hr l).2.1 s U (p G) (batch G) v,lab,?_⟩
  intro l
  rw [← width_multiple (ha l) (hr l).2.1]
  refine price_le hK hm hb hp.pos (pow_pos su.1 _) (cost _) (r l) (log G) hg h2 lp
    ?_ (hr l).2.2.2 (L l) (hL l).1 (hL l).2.1 (hL l).2.2
  exact separation_radius (by rw [NumberField.Embeddings.card];exact finrank_pos)
    hp.pos (hr l).2.2.1.2.1

/-- A scale comparison in the precise RMS normalization. Taking a logarithm
only when the argument is positive avoids the convention Real.log 0 = 0. -/
theorem rms_bound {F : Type} [Field F] [NumberField F] {b : ℕ} {w g : ℝ}
    {L : Set (Fin b → 𝓞 F)} (hb : 0 < b) (h : Prices b w g L) [f : Fintype ↥L] :
    √((∑ x : ↥L, energy x.val) / ((Nat.card ↥L:ℝ) * ((b:ℝ)*finrank ℚ F))) ≤
      exp (w + (logRoot F - log (2*π*exp 1))/2 + 3*bump g) := by
  have hl := h.1
  have he : 0 < finrank ℚ F := finrank_pos
  apply Real.sqrt_le_iff.mpr
  refine ⟨(exp_pos _).le, (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm (exp _ ^ 2), mul_assoc]
  exact h.2.2.2 f

theorem plus_le {t x : ℝ} (ht : 0 ≤ t) (h : x ≤ exp t) :
    log (max 1 x) ≤ t := by
  apply (log_le_iff_le_exp (lt_max_of_lt_left zero_lt_one)).mpr
  exact max_le (one_le_exp ht) h

theorem source_width {S : Finset ℕ} (hs : PrimeSet S) {p : ℕ} (hp : 0 < p)
    (x y j d₀ : ℕ) : ∃ U : ℕ, Supported (baseProduct S) p U ∧
    U^d₀ = p^(x*d₀-j*d₀) * ∏ q ∈ S, q^(y*d₀) := by
  refine ⟨_, width_root (Finset.prod_pos fun q hq => (hs q hq).pos) hp (x-j) y,?_⟩
  simp only [width_identity,Finset.prod_pow]

theorem rms_log {F : Type} [Field F] [NumberField F] {b : ℕ} {w g : ℝ}
    {L : Set (Fin b → 𝓞 F)} (hb : 0 < b) (h : Prices b w g L) [f : Fintype ↥L]
    (hw : 0 ≤ w + (logRoot F - log (2*π*exp 1))/2 + 3*bump g) :
    log (√((∑ x : ↥L, energy x.val) / ((Nat.card ↥L:ℝ) * ((b:ℝ)*finrank ℚ F)))) ≤
      w + (logRoot F - log (2*π*exp 1))/2 + 3*bump g := by
  have H := rms_bound hb h
  by_cases z : √((∑ x : ↥L, energy x.val) / ((Nat.card ↥L:ℝ) * ((b:ℝ)*finrank ℚ F))) = 0
  · rw [z,log_zero]
    exact hw
  · exact (log_le_iff_le_exp ((sqrt_nonneg _).lt_of_ne (Ne.symm z))).mpr H

end
end Erdos366.MomentProof
