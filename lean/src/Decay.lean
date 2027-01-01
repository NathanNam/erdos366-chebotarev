import Numbers
namespace Erdos366.Decay105
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 7500
open Filter Real Erdos366.LeafScale Erdos366.Length105 Erdos366.SiteGate
open Erdos366.VectorGate (rate)
open Erdos366.AgreeGate (penalty)
open OAI.NumberTheory.Beal
open scoped Topology

def envelope (G : ℕ) := exp (-((log G)^2)/4)

/-- A single envelope for the square-root term, the angular term and
the carry term, including the full factor b G^101. -/
theorem envelopes {c : ℝ} (hc : 0 < c) :
    ∀ᶠ G : ℕ in atTop,
      (Real.sqrt (c*batch G))⁻¹ ≤ envelope G ∧
      offset G ≤ envelope G ∧
      offset G * ceiling G ≤ envelope G := by
  filter_upwards [log_top.eventually (eventually_ge_atTop 110),
    log_top.eventually (eventually_ge_atTop (-log c)),eventually_gt_atTop (0:ℕ)] with G hx hlog hg
  have hb := batch_pos G
  have g : 0 < (G:ℝ) := by exact_mod_cast hg
  obtain ⟨l,h⟩ := log_batch G
  let x := log G
  change 110 ≤ x at hx
  change -log c ≤ x at hlog
  have lin : 110*x ≤ x^2 := by nlinarith
  have quad : 4*x^2 ≤ x^4 := by nlinarith [sq_nonneg (x^2-2)]
  change x^2 ≤ log (batch G) at l
  change log (batch G) ≤ x^2 + 1 at h
  refine ⟨?_,?_,?_⟩
  · rw [envelope,← log_le_log_iff (by positivity) (exp_pos _),log_exp,log_inv,
        log_sqrt (by positivity),log_mul hc.ne' hb.ne']
    change -((log c+log (batch G))/2) ≤ -(x^2)/4
    linarith
  · rw [offset,envelope,exp_le_exp]
    change -(x^4) ≤ -(x^2)/4
    linarith
  · unfold offset ceiling envelope
    rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,
      log_mul (exp_pos _).ne' (by positivity),log_exp,log_mul hb.ne' (by positivity),log_pow]
    change -(x^4)+(log (batch G)+↑(101:ℕ)*x) ≤ -(x^2)/4
    norm_num
    linarith

theorem absorb (K A : ℝ) :
    ∀ᶠ G : ℕ in atTop, K * (G:ℝ)^(400:ℕ) * envelope G ≤ (G:ℝ)^(-A) := by
  filter_upwards [log_top.eventually (eventually_ge_atTop K),
    log_top.eventually (eventually_ge_atTop (4*(401+A))),
    eventually_gt_atTop (1:ℕ)] with G hk hx hg
  have g : 1 < (G:ℝ) := by exact_mod_cast hg
  have pos : 0 < (G:ℝ) := by linarith
  have e : K ≤ exp (log G) := hk.trans (by linarith [add_one_le_exp (log G)])
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e
    (by positivity : 0 ≤ (G:ℝ)^400)) (exp_pos _).le) ?_
  unfold envelope
  rw [rpow_def_of_pos pos,← log_le_log_iff (by positivity) (exp_pos _),
    log_mul (by positivity) (exp_pos _).ne',log_mul (exp_pos _).ne' (by positivity),
    log_exp,log_exp,log_exp,log_pow]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_right hx (log_pos g).le]

def loss (S : Shape) (e G : ℕ) :=
  rate S (offset G) (fraction e * batch G) + penalty (levels S) (offset G) (ceiling G)

/-- Uniform after multiplication by the entire admissible price scale. -/
theorem uniform (S : Shape) (e : ℕ) (he : 0 < e) (A : ℝ) :
    ∀ᶠ G : ℕ in atTop, ∀ h w : ℝ, 0 ≤ h → h ≤ (G:ℝ)^300 →
      0 ≤ w → w ≤ 2*(G:ℝ)^100 → h*e*w * loss S e G ≤ (G:ℝ)^(-A) := by
  let a := constant (reach (levels S)) (levels S)
  let b := (404:ℝ)/25 * 2^(levels S) * (levels S)
  have ap : 0 ≤ a := by unfold a constant coefficient; positivity
  have bp : 0 ≤ b := by unfold b; positivity
  have cp : 0 < fraction e := by unfold fraction; positivity
  filter_upwards [envelopes cp,absorb (2*e*(2*a+b)) A] with G hG small
  intro h w h0 hi w0 wi
  have bound : loss S e G ≤ (2*a+b) * envelope G := by
    unfold loss rate penalty
    change a * (_ + _) + b * _ * _ ≤ _
    rw [mul_assoc b]
    linarith only [mul_le_mul_of_nonneg_left hG.1 ap,
      mul_le_mul_of_nonneg_left hG.2.1 ap,mul_le_mul_of_nonneg_left hG.2.2 bp]
  have cap : h*e*w ≤ (G:ℝ)^300*e*(2*(G:ℝ)^100) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hi (by positivity)) wi w0 (by positivity)
  refine (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ h*e*w)).trans ?_
  refine (mul_le_mul_of_nonneg_right cap
    (by unfold envelope; positivity : 0 ≤ (2*a+b) * envelope G)).trans ?_
  convert small using 1
  ring


/-- Split the allowable absolute error between the carry estimate
and installing the shadow. Both are used at exponent A+1. -/
theorem combine {α : Type} (u : Ultrafilter α) {β : Type}
    (t : Erdos366.QuotientTerm.Tree β Unit) {G e : ℕ} {A h w : ℝ}
    {S : Shape} {x : Asymptotic u}
    (g : 2 ≤ G)
    (err : h*e*w*loss S e G ≤ (G:ℝ)^(-(A+1)))
    (bound : Asymptotic.const u ((batch G:ℝ)*(Erdos366.QuotientTerm.rootSector t).mass *
       (h*e*w*(1-rate S (offset G) (fraction e * batch G) - penalty (levels S) (offset G) (ceiling G)))) -
       Erdos366.ShadowGate.budget u t G (A+1) (fun _ => 1) ≤ x) :
    Asymptotic.const u ((batch G:ℝ)*(Erdos366.QuotientTerm.rootSector t).mass *
       (h*e*w - (G:ℝ)^(-A))) ≤ x := by
  have g2 : (2:ℝ) ≤ G := by exact_mod_cast g
  have gp : 0 < (G:ℝ) := by linarith
  have two : 2*(G:ℝ)^(-(A+1)) ≤ (G:ℝ)^(-A) := by
    refine (mul_le_mul_of_nonneg_right g2 (by positivity : 0 ≤ (G:ℝ)^(-(A+1)))).trans ?_
    conv_lhs => lhs; rw [← rpow_one (G:ℝ)]
    rw [← rpow_add gp,show 1+ -(A+1) = -A by ring]
  unfold Erdos366.ShadowGate.budget at bound
  rw [Asymptotic.mk_const,← map_sub] at bound
  refine le_trans (Asymptotic.const_le.mpr ?_) bound
  rw [one_mul,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (batch_pos G).le
    (Erdos366.QuotientTerm.rootSector t).mass_pos.le)
  unfold loss at err
  linarith only [err,two]

end
section
open Filter Real Erdos366.AlignGate Erdos366.Length105
open Erdos366.BillGate

set_option autoImplicit false
set_option maxHeartbeats 6500000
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
open NumberField Module
open scoped Classical Topology


open Erdos366.TapPrice Erdos366.Projection
open Erdos366.ImageGate Erdos366.SameGate
variable {β : Type}
open Erdos366.SameGate

open Erdos366.RingGate Erdos366.ShadowHeight

variable {E : Type} [Field E] [NumberField E] {Z : Type} [Fintype Z]
  {G D : ℕ} [Fintype β]


open Erdos366.DigitMotion (letters)
open Erdos366.JointGate (Aligned)
open Erdos366.SiteGate (Shape offset levels)
open Erdos366.AgreeGate (penalty)
open OAI.NumberTheory.Transcendence.Arith WindowPrice

variable {F : Type} [Field F] [NumberField F]

/-- For one width, one finite table works simultaneously at every height.
The error is absolute in the normalized units, even at height zero. -/
def Lower (P : WindowPrice.System F) (a : ℝ) (A : Sites (𝓞 E) Z (batch G)) (D : ℕ)
    (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
    (L : β → Set (Fin (batch G) → 𝓞 E)) [∀ l, Fintype ↥(L l)] [∀ l, Nonempty ↥(L l)]
    (I : Sector) (t : Tree β Unit) (tag : β → Sector) (size : ℝ) (n : Z → ℕ) (w : ℝ) :=
  let U := background (fun n => ↥(L n)) tag
  let x := Erdos366.ImageGate.inputs M L
  let basis := table A.pos A.delta (frame E)
  let op : Unit → Law (Fin (batch G) × Index E) := fun _ => coordinates basis
  ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (V : Env Y) (p : Path U V)
    (v : Y → Vec (Fin (batch G) × Index E)) (r : Design),
    Form I (slack G) (cap t G) op x t p v ∧ Layout I (slack G) (cap t G) op r x t p v ∧
    V.Typed (rootSector t) v ∧
    (∀ y i (σ : E →+* ℂ), ‖σ (frame E (fun j => v y (i,j)))‖ ≤ exp size) ∧
    Priced (slack G) (cap t G) x t p v ∧
    (∃ n, Fits v n ∧ ∀ y y', Erdos366.Literal.encode (Fin (batch G) × Index E) n (v y) =
      Erdos366.Literal.encode (Fin (batch G) × Index E) n (v y') → v y = v y') ∧

    ∀ (place : FinPlace F) (model : ScaledModel place 0), model.testPrice.SameTaps P.C →
      let Γ := letters model.series tag (fun l => ↥(L l))
      ∃ k : ∀ i, Copy (Γ.A i) Y,
        Same p (fun _ => id) Γ k I (slack G) (cap t G) op r x t v ∧
        ∃ Δ : Ctx model.series (fun i => (k i).V),
          Estimate p Γ k x t v (fun _ => 1) (cap t G) (slack G) (fun _ => id) Δ ∧
          (∀ C : ℝ, Ready D (finrank ℚ E) G C → Within p Γ k Δ (fun _ => 1) t G C) ∧
          LiteralRates D (finrank ℚ E) G 1 p I op x t v Γ (fun _ => id) k Δ ∧
          ImageRates A D M I t v Γ (fun _ => id) k Δ 1 ∧
          ∀ h : ℝ, 0 ≤ h → h ≤ marker G →
            Asymptotic.const model.U ((batch G:ℝ) * (rootSector t).mass *
              (h*finrank ℚ E*w - (G:ℝ)^(-a))) ≤
              Erdos366.ReplaceGate.charge Δ (fun i y => Erdos366.RingGate.reduction A n
                (basis (v ((k i).top y)))) h

theorem apply_error {P : WindowPrice.System F} {S : Shape}
    {A : Sites (𝓞 E) Z (batch G)}
    {M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E)}
    {L : β → Set (Fin (batch G) → 𝓞 E)} [∀ l, Fintype ↥(L l)] [∀ l, Nonempty ↥(L l)]
    {tag : β → Sector} {I : Sector} {t : Tree β Unit} {size w : ℝ} {n : Z → ℕ}
    {a : ℝ} (g : 2 ≤ G) (ready : Ready D (finrank ℚ E) G (a+1))
    (small : ∀ h : ℝ, 0 ≤ h → h ≤ marker G →
      h*finrank ℚ E*w*Erdos366.Decay105.loss S (finrank ℚ E) G ≤ (G:ℝ)^(-(a+1)))
    (pkg : Concrete P S A D M L I t tag size n w) :
    Lower P a A D M L I t tag size n w := by
  obtain ⟨Y,fy,ny,V,p,v,r,fo,la,ty,bo,pr,fit,run⟩ := pkg
  refine ⟨Y,fy,ny,V,p,v,r,fo,la,ty,bo,pr,fit,?_⟩
  intro place model agree Γ
  obtain ⟨k,b,Δ,st,wit,lit,im,go⟩ := run place model agree
  exact ⟨k,b,Δ,st,wit,lit,im,fun h hh top =>
    combine model.U t g (small h hh top) (go h hh top (a+1) ready)⟩

end

section
open Filter Real Erdos366.AlignGate Erdos366.Length105
open Erdos366.BillGate
open Erdos366.JointGate (Aligned)

set_option autoImplicit false
set_option maxHeartbeats 6500000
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
open NumberField Module
open scoped Classical Topology


open Erdos366.AgreeGate (Batch)
open Erdos366.ImageGate Erdos366.SameGate
variable {β : Type}
open Erdos366.SameGate

open Erdos366.WidthRange Erdos366.RingGate
open Erdos366.BatchGate (PrimeSet Places Split lengths)
open OAI.NumberTheory.Transcendence.Arith

variable (E : Type) [Field E] [NumberField E]


variable {F : Type} [Field F] [NumberField F]

/-- All widths now have the numerical length bounds and the charge bound. -/
def LowerRange [Fintype β] (P : WindowPrice.System F) (a : ℝ) (t : Tree β Unit) (S : Finset ℕ) (u : Tree β Unit) (D : ℕ) (K : ℝ) (d₀ p G : ℕ) (hb : 0 < batch G) :=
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
          Aligned (outline t) (Erdos366.SiteGate.offset G) (rootSector u)
            (lengths s H p b d) (sectorOf u) n u ∧
          (∑ l, log (Nat.card ↥(L l)) = (b:ℝ)*finrank ℚ E*reserved S (finrank ℚ E) d₀ p G j) ∧
          (∀ v, fraction (finrank ℚ E) * (b:ℝ) ≤ lengths s H p b d v) ∧
          (∀ v, (lengths s H p b d v:ℝ) ≤ ceiling G) ∧
          ∃ (_ : ∀ l, Fintype ↥(L l)) (_ : ∀ l, Nonempty ↥(L l)),
            Billed (actual s hb δ h) D M L Erdos366.ShadowAngles.ambient u (sectorOf u)
              (reserved S (finrank ℚ E) d₀ p G j +
               lossFactor (nodes u) (finrank ℚ E) K S * (log G)^5) (∀ l, occurs l u) ∧
            Lower P a (actual s hb δ h) D M L Erdos366.ShadowAngles.ambient u (sectorOf u)
              (reserved S (finrank ℚ E) d₀ p G j +
               lossFactor (nodes u) (finrank ℚ E) K S * (log G)^5)
              (lengths s H p b d) (reserved S (finrank ℚ E) d₀ p G j)

variable [IsTotallyComplex E] [IsGalois ℚ E]

/-- One-sided raw saturation for the actual quotient. No condition on
lengths, the existence of the comparison system, or the rate is assumed. -/
theorem quotient_lower (F : Type) [Field F] [NumberField F] [Fintype β] (S : Finset ℕ) (hs : PrimeSet S)
    (f : β → ℕ) (hf : ∀ i, 0 < f i) (h : ∑ n, 1 / (2:ℝ) ^ f n = 1) :
    ∃ P : WindowPrice.System F, (∃ Z : ScaledModel P.v₀ 0, Z.testPrice.SameTaps P.C) ∧
    ∃ t : Tree β Unit, Erdos366.SiteGate.levels (outline t) = depth t ∧ Separate t ∧ (∀ n, occurs n t) ∧ (∀ n, level t n = f n) ∧
    (∀ n, share t n = 1 / (2:ℝ) ^ f n) ∧
    (∀ d : ℕ, (∀ n, ∃ a : ℕ, (1 / (2:ℝ) ^ f n) * d = (a : ℝ)) → denom t ∣ d) ∧
    ∃ K, Control E K ∧
    ∃ p : ℕ → ℕ, Tendsto (fun G => log (p G) / (log (G:ℝ))^3) atTop (𝓝 1) ∧
    Tendsto (fun G => (digits (finrank ℚ E) (denom t) G:ℝ) / batch G) atTop
      (𝓝 (1 / (4*(finrank ℚ E:ℝ)))) ∧
    Tendsto (fun G => ((x (denom t) (p G) G * (denom t) : ℕ) : ℝ) / ((G:ℝ)^100 / log (p G))) atTop (𝓝 1) ∧
    Tendsto (fun G : ℕ => ((y (denom t) G * (denom t) : ℕ) : ℝ) / (G:ℝ)^99) atTop (𝓝 1) ∧
    Tendsto (fun G => reserved S (finrank ℚ E) (denom t) (p G) G 0 / (G:ℝ)^100) atTop (𝓝 1) ∧
    ∀ A : ℝ, ∀ᶠ G in atTop, (p G).Prime ∧ p G ∉ S ∧ Split E (p G) ∧
      3*bump (log G) ≤ (G:ℝ)^(-(A+1)) ∧
      0 < digits (finrank ℚ E) (denom t) G ∧ (denom t) ∣ digits (finrank ℚ E) (denom t) G ∧
      0 < G ∧ G ≤ x (denom t) (p G) G ∧ G ≤ y (denom t) G ∧
      (∀ j ≤ G, reserved S (finrank ℚ E) (denom t) (p G) G j =
        reserved S (finrank ℚ E) (denom t) (p G) G 0 - (j:ℝ) * (((denom t):ℝ) * log (p G))) ∧
      Ready (depth t) (finrank ℚ E) G (A+1) ∧
      ∃ (hb : 0 < batch G) (u : Tree β Unit),
        Erdos366.ShadowAngles.Matches (exp (-((log G)^4))) t u ∧ Separate u ∧ nodes u = nodes t ∧
        depth u = depth t ∧ share u = share t ∧ (∀ l, occurs l u ↔ occurs l t) ∧
        Centered (Erdos366.ShadowGate.radius G) (rootSector u) ∧ Ordered Erdos366.ShadowAngles.ambient u ∧
        LowerRange E P A t S u (depth t) K (denom t) (p G) G hb := by
  obtain ⟨P,model,t,shp,sep,occ,lev,shares,least,K,ck,p,asym,ratio,hx,hy,initial,run⟩ :=
    actual_lower E F S hs f hf h
  have he : 0 < finrank ℚ E := finrank_pos
  refine ⟨P,model,t,shp,sep,occ,lev,shares,least,K,ck,p,asym,ratio,hx,hy,initial,fun A => ?_⟩
  filter_upwards [run (A+1),thresholds he ratio initial,eventually_ge_atTop (2:ℕ),
    uniform (outline t) _ he (A+1)] with G sel cut big small
  obtain ⟨pr,out,split,err,pd,div,hG,gx,gy,linear,ready,hb,u,
    matched,su,n,du,sh,supp,cent,ord,range⟩ := sel
  refine ⟨pr,out,split,err,pd,div,hG,gx,gy,linear,ready,hb,u,
    matched,su,n,du,sh,supp,cent,ord,?_⟩
  obtain ⟨δ,one,bd,prep,M,hm,hm',data⟩ := range
  refine ⟨δ,one,bd,prep,M,hm,hm',?_⟩
  intro j hj H
  obtain ⟨L,n,len,lab,half,tot,det,lp,q,vol,lo,hi,fi,ne,built,table⟩ := data j hj
  have w : reserved S (finrank ℚ E) (denom t) (p G) G j ≤ 2*(G:ℝ)^100 := by
    rw [linear j hj]
    exact (sub_le_self _ (mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (log_nonneg (by exact_mod_cast pr.pos : (1:ℝ) ≤ p G))))).trans cut.2.2
  have wp : 0 ≤ reserved S (finrank ℚ E) (denom t) (p G) G j := by
    unfold reserved Erdos366.BatchGate.width
    refine add_nonneg (log_nonneg ?_) (mul_nonneg (by positivity)
      (log_nonneg (by exact_mod_cast pr.pos)))
    have pos : 0 < H := Nat.mul_pos (pow_pos pr.pos _)
      (Finset.prod_pos fun k hk => pow_pos (hs k hk).pos _)
    exact_mod_cast (show 1 ≤ H from pos)
  exact ⟨L,n,len,lab,half,tot,det,lp,q,vol,lo,hi,fi,ne,built,
    apply_error big ready (fun h hh top => small h _ hh top wp w) table⟩

end
end Erdos366.Decay105

set_option pp.maxSteps 500000
set_option pp.deepTerms true
#check Erdos366.Decay105.envelope
#print axioms Erdos366.Decay105.envelope
#check Erdos366.Decay105.envelopes
#print axioms Erdos366.Decay105.envelopes
#check Erdos366.Decay105.absorb
#print axioms Erdos366.Decay105.absorb
#check Erdos366.Decay105.loss
#print axioms Erdos366.Decay105.loss
#check Erdos366.Decay105.uniform
#print axioms Erdos366.Decay105.uniform
#check Erdos366.Decay105.combine
#print axioms Erdos366.Decay105.combine
#check Erdos366.Decay105.Lower
#print axioms Erdos366.Decay105.Lower
#check Erdos366.Decay105.apply_error
#print axioms Erdos366.Decay105.apply_error
#check Erdos366.Decay105.LowerRange
#print axioms Erdos366.Decay105.LowerRange
#check Erdos366.Decay105.quotient_lower
#print axioms Erdos366.Decay105.quotient_lower
#print Erdos366.Decay105.Lower
#print Erdos366.Decay105.LowerRange
