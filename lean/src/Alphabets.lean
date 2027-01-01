import Uniform

namespace Erdos366.MomentProof
open Real NumberField Module Erdos366.CellGate Filter
open OAI.NumberTheory.Transcendence.Arith Erdos366.RingGate Erdos366.BatchGate
open Erdos366.LeafScale Erdos366.CollisionGate
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000


variable (E : Type) [Field E] [NumberField E]

def sourceH (S : Finset ℕ) (p d₀ x y j : ℕ) :=
  p^(x*d₀-j*d₀) * ∏ q ∈ S, q^(y*d₀)

def LogPrices {b : ℕ} (w g : ℝ) (L : Set (Fin b → 𝓞 E)) :=
  Finite ↥L ∧ 0 < log (Nat.card ↥L) ∧
  log (Nat.card ↥L) = (b:ℝ)*finrank ℚ E*w ∧
  (∀ x ∈ L, ∀ i σ, log (max 1 ‖(σ : E →+* ℂ) (x i)‖) ≤ w+3*g^3) ∧
  ∀ _ : Fintype ↥L,
    log (√((∑ x : ↥L, energy x.val) / ((Nat.card ↥L:ℝ) * ((b:ℝ)*finrank ℚ E)))) ≤
      w + (logRoot E - log (2*π*exp 1))/2 + 3*bump g

/-- The matrix precedes all three indices. Thus the same matrices work
at once for all choices a₁=x d₀, a₂=y d₀ and j₀=j in the source range. -/
def SourceAt {β : Type} (S : Finset ℕ) (c : β → ℝ)
    (d₀ b p d : ℕ) (g : ℝ) (hb : 0 < b) :=
  let s := Places E (insert p S)
  ∃ (δ : 𝓞 E) (h : ∀ v ∈ s, OneStep v δ),
    Prepared (actual s hb δ h) ∧
    ∃ M : β → Matrix (Fin b) (Fin b) (𝓞 E),
      (∀ l i j (σ : E →+* ℂ), log (max 1 ‖σ (M l i j)‖) ≤ 3*g^3) ∧
      ∀ x y j : ℕ, j ≤ x →
        let H := sourceH S p d₀ x y j
        ∃ (L : β → Set (Fin b → 𝓞 E)) (n : β → ↥s → ℕ),
          (∀ l v, (n l v : ℝ) = c l * lengths s H p b d v) ∧
          Labels (actual s hb δ h) M L n ∧
          ∀ l, LogPrices E (c l * width H p b d) g (L l)

theorem take_logs {b : ℕ} {w g : ℝ} {L : Set (Fin b → 𝓞 E)} (hb : 0 < b)
    (hg : 100 ≤ g) (hD : -(logRoot E - log (2*π*exp 1)) ≤ g^2)
    (hw : 2*g^2 ≤ w) (h : Prices b w g L) : LogPrices E w g L := by
  have he : 0 < finrank ℚ E := finrank_pos
  have hw' : 0 < w := by nlinarith
  refine ⟨Nat.finite_of_card_ne_zero h.1.ne',?_,h.2.1,?_,?_⟩
  · rw [h.2.1]
    positivity
  · intro x hx i σ
    exact plus_le (by positivity) (h.2.2.1 x hx i σ)
  · intro f
    exact rms_log hb h (by linarith [(bump_range g).1,sq_nonneg g])

theorem sourceAt_of_alphabet {β : Type} (S : Finset ℕ) (hs : PrimeSet S)
    {c : β → ℝ} (hc : ∀ l, 0 < c l) {d₀ b p d : ℕ} {g : ℝ} {hb : 0 < b}
    (hp : 0 < p) (hg : 100 ≤ g) (hD : -(logRoot E - log (2*π*exp 1)) ≤ g^2)
    (hi : ∀ l, 2*g^2 ≤ (c l * (d:ℝ) / b) * log p)
    (h : AlphabetAt E S c d₀ b p d g hb) :
    SourceAt E S c d₀ b p d g hb := by
  obtain ⟨δ,one,_,prep,M,m,f⟩ := h
  refine ⟨δ,one,prep,M,fun l i j σ => plus_le (by positivity) (m l i j σ),?_⟩
  intro x y j _ H
  obtain ⟨U,hu,eq⟩ := source_width hs hp x y j d₀
  have same : U^d₀ = H := eq
  obtain ⟨L,n,hn,lab,pr⟩ := f U hu
  rw [same] at hn pr
  refine ⟨L,n,hn,lab,fun l => take_logs E hb hg hD ?_ (pr l)⟩
  calc
    _ ≤ (c l * (d:ℝ) / b) * log p := hi l
    _ ≤ _ := by
      unfold width
      rw [mul_add]
      exact le_add_of_nonneg_of_le (mul_nonneg (hc l).le (Real.log_natCast_nonneg H)) (by apply le_of_eq; ring)

variable [IsTotallyComplex E] [IsGalois ℚ E]

/-- Spectral, Lemma 7.5, with an explicit uniform negligible error.
G ranges over natural numbers. No a priori choice of the split primes. -/
theorem source_alphabets {β : Type} [Finite β] (S : Finset ℕ) (hs : PrimeSet S)
    {c : β → ℝ} {a : β → ℕ} {d₀ : ℕ} (h₀ : 0 < d₀)
    (hc : ∀ l, 0 < c l) (hc' : ∀ l, c l ≤ 1) (ha : ∀ l, c l*d₀ = (a l:ℝ)) :
    ∃ p : ℕ → ℕ, Tendsto (fun G => log (p G) / (log (G:ℝ))^3) atTop (𝓝 1) ∧
    Tendsto (fun G => (digits (finrank ℚ E) d₀ G:ℝ) / batch G) atTop
      (𝓝 (1 / (4*(finrank ℚ E:ℝ)))) ∧
    ∀ A : ℝ, ∀ᶠ G in atTop, (p G).Prime ∧ p G ∉ S ∧ Split E (p G) ∧
      3*bump (log G) ≤ (G:ℝ)^(-A) ∧
      ∃ hb : 0 < batch G, SourceAt E S c d₀ (batch G) (p G)
        (digits (finrank ℚ E) d₀ G) (log G) hb := by
  obtain ⟨p,asym,good⟩ := alphabets E S hs h₀ hc hc' ha
  have he : 0 < finrank ℚ E := finrank_pos
  refine ⟨p,asym,digits_ratio he h₀,fun A => ?_⟩
  filter_upwards [good,bump_negligible A,log_top.eventually (eventually_ge_atTop 100),
    log2_top.eventually (eventually_ge_atTop (-(logRoot E - log (2*π*exp 1)))),
    eventually_all.mpr (fun l => eventually_high he h₀ (hc l) (hc' l) asym)]
    with G h err hg hD hi
  obtain ⟨prime,out,split,hb,all⟩ := h
  exact ⟨prime,out,split,err,hb,sourceAt_of_alphabet E S hs hc prime.pos hg hD
    (fun l => (hi l).2.2.2.2.1) all⟩

end
end Erdos366.MomentProof
