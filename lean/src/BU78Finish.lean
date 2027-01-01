import BU78Apply
import AW78Budget
namespace Erdos366.SameGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 7500
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open Filter Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.Literal
open Erdos366.FiniteShadow Erdos366.MomentProof
open Erdos366.WidthRange Erdos366.RingGate
open Erdos366.BatchGate (PrimeSet Places Split lengths)
open Erdos366.CellGate (logRoot)
open NumberField Module OAI.NumberTheory.Transcendence.Arith
open scoped Classical Topology
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {β : Type}

/-- Real length assignments from the alphabet become exact natural lengths
at each cut, with identical halves on the two sides of every gate. -/
theorem half_lengths {V : Type} {t : Tree β Unit} (ht : Separate t) (d : β → V → ℕ)
    (R : V → ℝ) (hf : ∀ n, occurs n t → ∀ v, (d n v : ℝ) = share t n * R v) :
    ∃ q, Erdos366.RawPacket.halves d t q ∧ ∀ v, (q v : ℝ) = R v := by
  induction t generalizing R with
  | leaf J n =>
    exact ⟨d n,rfl,fun v => by simpa [share,level] using hf n rfl v⟩
  | node J m l r il ir =>
    obtain ⟨a,hal,hal'⟩ := il ht.1 (fun v => R v/2) (fun n hn v => by
      rw [hf n (Or.inl hn) v,share,level,ite_eq_left hn,share,pow_succ]
      ring)
    obtain ⟨b,hbr,hbr'⟩ := ir ht.2.1 (fun v => R v/2) (fun n hn v => by
      have no : ¬ occurs n l := fun e => ht.2.2 n e hn
      rw [hf n (Or.inr hn) v,share,level,ite_eq_right no,share,pow_succ]
      ring)
    have eq : a = b := by
      funext v
      exact Nat.cast_injective (R := ℝ) ((hal' v).trans (hbr' v).symm)
    subst b
    refine ⟨a+a,⟨a,rfl,hal,hbr⟩,fun v => ?_⟩
    rw [Pi.add_apply,Nat.cast_add,hal']
    ring

/-- On any tree using every label, the bijections onto the residue
classes recover the entire letter tuple from the integral leaf ports. -/
theorem determines_letters (E : Type) [Field E] [NumberField E]
    {b : ℕ} {V : Type} {A : Sites (𝓞 E) V b}
    {M : β → Matrix (Fin b) (Fin b) (𝓞 E)}
    {L : β → Set (Fin b → 𝓞 E)} {n : β → V → ℕ}
    (h : Labels A M L n) {t : Tree β Unit} (all : ∀ l, occurs l t) :
    Determines (ports (A := fun l => ↥(L l))
      (fun l a (ij : Fin b × Erdos366.ShadowField.Index E) =>
        (Erdos366.ShadowField.frame E).symm ((M l).mulVec a.val ij.1) ij.2)) t := by
  refine whole_table all _ ?_
  intro l x y e
  have eq : (M l).mulVec x.val = (M l).mulVec y.val := by
    funext i
    apply (Erdos366.ShadowField.frame E).symm.injective
    funext j
    exact congrFun e (i,j)
  apply (h l).1
  unfold digitsAt
  rw [eq]

variable (E : Type) [Field E] [NumberField E]

/-- Shared arithmetic data precede the choice of reserve index. The
output of Built uses those very matrices, elements and finite sets. -/
def Simultaneous [Fintype β] (S : Finset ℕ) (u : Tree β Unit) (D : ℕ) (K A : ℝ) (d₀ p G : ℕ) (hb : 0 < batch G) :=
  let c := share u
  let s := Places E (insert p S)
  let b := batch G
  let d := digits (finrank ℚ E) d₀ G
  ∃ (δ : 𝓞 E) (h : ∀ v ∈ s, OneStep v δ),
    (∀ σ : E →+* ℂ, ‖σ δ‖ ≤ (((∏ q ∈ insert p S, q^2) / 2 : ℕ) : ℝ) * Erdos366.RingGate.mass σ) ∧
    Prepared (actual s hb δ h) ∧
    ∃ M : β → Matrix (Fin b) (Fin b) (𝓞 E),
      (∀ l i j (σ : E →+* ℂ), ‖σ (M l i j)‖ ≤ exp (3*(log G)^3)) ∧
      (∀ l i j (σ : E →+* ℂ), log (max 1 ‖σ (M l i j)‖) ≤ 3*(log G)^3) ∧
      ∀ j : ℕ, j ≤ G →
        let H := sourceH S p d₀ (x d₀ p G) (y d₀ G) j
        ∃ (L : β → Set (Fin b → 𝓞 E)) (n : β → ↥s → ℕ),
          (∀ l v, (n l v : ℝ) = c l * lengths s H p b d v) ∧
          Labels (actual s hb δ h) M L n ∧
          Erdos366.RawPacket.halves n u (lengths s H p b d) ∧
          Erdos366.RawPacket.total n u = lengths s H p b d ∧
          ((∀ l, occurs l u) →
            Determines (ports (A := fun l => ↥(L l))
              (fun l a (ij : Fin b × Erdos366.ShadowField.Index E) =>
                (Erdos366.ShadowField.frame E).symm ((M l).mulVec a.val ij.1) ij.2)) u) ∧
          (∀ l, LogPrices E (c l * reserved S (finrank ℚ E) d₀ p G j) (log G) (L l)) ∧
          ∃ (_ : ∀ l, Fintype ↥(L l)) (_ : ∀ l, Nonempty ↥(L l)),
            Built E D G hb S δ u M L (reserved S (finrank ℚ E) d₀ p G j) K A

variable [IsTotallyComplex E] [IsGalois ℚ E]

/-- Actual primes, rounded widths, centered geometry and one uniform
shadow construction on the associated alphabets for every reserve index. -/
theorem same_batch [Fintype β] (S : Finset ℕ) (hs : PrimeSet S)
    (t : Tree β Unit) (ht : Separate t) :
    ∃ K, Control E K ∧
    ∃ p : ℕ → ℕ, Tendsto (fun G => log (p G) / (log (G:ℝ))^3) atTop (𝓝 1) ∧
    Tendsto (fun G => (digits (finrank ℚ E) (denom t) G:ℝ) / batch G) atTop
      (𝓝 (1 / (4*(finrank ℚ E:ℝ)))) ∧
    Tendsto (fun G => ((x (denom t) (p G) G * (denom t) : ℕ) : ℝ) / ((G:ℝ)^100 / log (p G))) atTop (𝓝 1) ∧
    Tendsto (fun G : ℕ => ((y (denom t) G * (denom t) : ℕ) : ℝ) / (G:ℝ)^99) atTop (𝓝 1) ∧
    Tendsto (fun G => reserved S (finrank ℚ E) (denom t) (p G) G 0 / (G:ℝ)^100) atTop (𝓝 1) ∧
    ∀ A : ℝ, ∀ᶠ G in atTop, (p G).Prime ∧ p G ∉ S ∧ Split E (p G) ∧
      3*bump (log G) ≤ (G:ℝ)^(-A) ∧
      0 < digits (finrank ℚ E) (denom t) G ∧ (denom t) ∣ digits (finrank ℚ E) (denom t) G ∧
      0 < G ∧ G ≤ x (denom t) (p G) G ∧ G ≤ y (denom t) G ∧
      (∀ j ≤ G, reserved S (finrank ℚ E) (denom t) (p G) G j =
        reserved S (finrank ℚ E) (denom t) (p G) G 0 - (j:ℝ) * (((denom t):ℝ) * log (p G))) ∧
      Ready (depth t) (finrank ℚ E) G A ∧
      ∃ (hb : 0 < batch G) (u : Tree β Unit),
        Matches (exp (-((log G)^4))) t u ∧ Separate u ∧ nodes u = nodes t ∧
        depth u = depth t ∧ share u = share t ∧ (∀ l, occurs l u ↔ occurs l t) ∧
        Centered (Erdos366.ShadowGate.radius G) (rootSector u) ∧ Ordered Erdos366.ShadowAngles.ambient u ∧
        Simultaneous E S u (depth t) K A (denom t) (p G) G hb := by
  have hd : 0 < denom t := by unfold denom; positivity
  have hc : ∀ n, 0 < share t n := by intro n; unfold share; positivity
  have hc' : ∀ n, share t n ≤ 1 := fun n => div_le_one_of_le₀
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (by positivity)
  obtain ⟨p,asym,good⟩ := alphabets E S hs hd hc hc' (clears t)
  obtain ⟨K,ck,go⟩ := apply_all E (depth t)
  have hp := good.mono fun _ h => h.1
  have he : 0 < finrank ℚ E := finrank_pos
  obtain ⟨hx,hy,hxy⟩ := rounded_sizes hd hp asym
  refine ⟨K,ck,p,asym,digits_ratio he hd,hx,hy,initial S hs he hd hp asym,fun A => ?_⟩
  filter_upwards [good,bump_negligible A,log_top.eventually (eventually_ge_atTop 100),
    log2_top.eventually (eventually_ge_atTop (-(logRoot E - log (2*π*exp 1)))),
    eventually_all.mpr (fun l => eventually_high he hd (hc l) (hc' l) asym),
    hxy,eventually_gt_atTop (0:ℕ),eventually_high he hd zero_lt_one le_rfl asym,
    asym.eventually (ge_mem_nhds (show (1:ℝ) < 2 by norm_num)),go A,
    Erdos366.ShadowAngles.realize (β := β) (depth t)]
    with G h err hg hD hi hG Gpos hdig slim cost ang
  obtain ⟨prime,out,split,hb,α⟩ := h
  obtain ⟨δ,one,bd,prep,M,m,f⟩ := α
  obtain ⟨u,center,du,ord,matchu⟩ := ang t le_rfl
  obtain ⟨hu,nu,support,lev⟩ := transport matchu ht
  have equal : share u = share t := by unfold share; rw [lev]
  have hg' : 1 ≤ log G := by linarith only [hg]
  have pq : log (p G) ≤ 2*(log G)^3 :=
    (div_le_iff₀ (by positivity : 0 < (log G)^3)).mp slim
  refine ⟨prime,out,split,err,hdig.1,hdig.2.1,Gpos,hG.1,hG.2,?_,cost.1,hb,u,
    matchu,hu,nu,du,equal,support,center,ord,δ,one,bd,prep,M,m,
    fun l i j σ => plus_le (by positivity) (m l i j σ),?_⟩
  · intro j hj
    rw [expansion hs prime.pos (hj.trans hG.1),expansion hs prime.pos (Nat.zero_le _),
      Nat.cast_zero,zero_mul,sub_zero]
  intro j hj H
  obtain ⟨U,hu',eq⟩ := source_width hs prime.pos (x (denom t) (p G) G) (y (denom t) G) j (denom t)
  have same : U^(denom t) = H := eq
  obtain ⟨L,n,hn,lab,pr⟩ := f U hu'
  rw [same] at hn pr
  have lp : ∀ l, LogPrices E
      (share u l * reserved S (finrank ℚ E) (denom t) (p G) G j) (log G) (L l) := by
    rw [equal]
    intro l
    refine take_logs E hb hg hD ?_ (pr l)
    calc
      _ ≤ (share t l * (digits (finrank ℚ E) (denom t) G:ℝ) / batch G) * log (p G) :=
        (hi l).2.2.2.2.1
      _ ≤ _ := by
        unfold reserved Erdos366.BatchGate.width
        rw [mul_add]
        exact le_add_of_nonneg_of_le (mul_nonneg (hc l).le (Real.log_natCast_nonneg H))
          (by apply le_of_eq; ring)
  let fi : ∀ l, Fintype ↥(L l) := fun l => @Fintype.ofFinite _ (lp l).1
  let ne : ∀ l, Nonempty ↥(L l) := fun l => populated E (lp l)
  let len := lengths (Places E (insert (p G) S)) H (p G) (batch G)
    (digits (finrank ℚ E) (denom t) G)
  have key : ∀ l v, (n l v : ℝ) = share u l * (len v:ℝ) := by
    rw [equal]
    exact hn
  obtain ⟨d,hh,heq⟩ := half_lengths hu n (fun v => (len v:ℝ)) (fun l _ => key l)
  have hdl : d = len := funext (fun v => Nat.cast_injective (R := ℝ) (heq v))
  rw [hdl] at hh
  refine ⟨L,n,key,lab,hh,Erdos366.RawPacket.dyadic_total hh,
    fun used => determines_letters E lab used,lp,fi,ne,?_⟩
  exact cost.2 hb S (p G) prime.pos out δ bd hu du.le center ord M L _ hg' pq m lp

end
end Erdos366.SameGate
