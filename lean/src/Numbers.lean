import BX78Finish
namespace Erdos366.Length105
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8500
open Filter Real NumberField Module
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.MomentProof Erdos366.LeafScale Erdos366.WidthRange
open Erdos366.BatchGate Erdos366.RingGate Erdos366.JointGate
open Erdos366.QuotientTerm Erdos366.RawPacket Erdos366.SameGate
open Erdos366.AlignGate
open scoped Classical Topology
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {E : Type} [Field E] [NumberField E] {S : Finset ℕ} {q G j d₀ e : ℕ}

def fraction (e : ℕ) : ℝ := 1 / (8 * (e:ℝ))
def ceiling (G : ℕ) : ℝ := (batch G:ℝ) * (G:ℝ)^(101:ℕ)

/-- At the extra prime one keeps the low digit allowance even when
the exponent of that prime in H is zero. Every other place is in S. -/
theorem lower (hs : PrimeSet S) (hq : q.Prime) (hd : 0 < d₀)
    (hy : 0 < y d₀ G) (he : 0 < e)
    (dig : fraction e ≤ (digits e d₀ G:ℝ) / batch G)
    (v : ↥(Places E (insert q S))) :
    fraction e * (batch G:ℝ) ≤
      (lengths _ (sourceH S q d₀ (x d₀ q G) (y d₀ G) j) q (batch G) (digits e d₀ G) v:ℝ) := by
  let H := sourceH S q d₀ (x d₀ q G) (y d₀ G) j
  by_cases eq : v.val.resPrime.val = q
  · refine ((le_div_iff₀ (batch_pos _)).mp dig).trans ?_
    unfold lengths
    rw [ite_eq_left eq]
    exact_mod_cast Nat.le_add_left _ _
  have hv : v.val.resPrime.val ∈ S :=
    (Finset.mem_insert.mp ((mem_places _ v.val).mp v.property)).resolve_left eq
  have dvd : v.val.resPrime.val ∣ H := by
    apply dvd_mul_of_dvd_right
    exact dvd_trans (dvd_pow_self _ (Nat.mul_pos hy hd).ne')
      (Finset.dvd_prod_of_mem _ hv)
  have hp : 0 < H := Nat.mul_pos (pow_pos hq.pos _)
    (Finset.prod_pos fun p mem => pow_pos (hs p mem).pos _)
  have hk : 0 < power H v.val := (hs _ hv).factorization_pos_of_dvd hp.ne' dvd
  have hc : fraction e ≤ 1 := by
    have h1 : (1:ℝ) ≤ e := by exact_mod_cast he
    exact (div_le_one (by positivity : (0:ℝ) < 8*e)).mpr (by linarith)
  refine (mul_le_of_le_one_left (batch_pos G).le hc).trans ?_
  exact_mod_cast (Nat.le_mul_of_pos_right (batch G) (Nat.mul_pos v.val.e_pos hk)).trans
    (Nat.le_add_right _ (if v.val.resPrime.val = q then digits e d₀ G else 0))

/-- Each individual length times log 2 is at most the total volume. -/
theorem local_volume {Z : Type} [Fintype Z] {n : Z → ℕ} {F : Z → Type}
    [∀ i, Field (F i)] [∀ i, Fintype (F i)] (i : Z) :
    (n i:ℝ) * log 2 ≤ Erdos366.VectorGate.size F n := by
  have low (k : Z) : (2:ℝ) ≤ Nat.card (F k) := by
    exact_mod_cast (show 2 ≤ Nat.card (F k) from Finite.one_lt_card)
  refine le_trans (mul_le_mul_of_nonneg_left (log_le_log (by norm_num) (low i))
    (by positivity : 0 ≤ (n i:ℝ))) ?_
  exact Finset.single_le_sum (f := fun k => (n k:ℝ) * log (Nat.card (F k)))
    (fun k _ => mul_nonneg (by positivity) (log_nonneg (by linarith [low k])))
    (Finset.mem_univ i)

theorem upper {Z : Type} [Fintype Z] {n : Z → ℕ} {F : Z → Type}
    [∀ i, Field (F i)] [∀ i, Fintype (F i)] {w : ℝ}
    (vol : Erdos366.VectorGate.size F n = (batch G:ℝ)*e*w)
    (big : 2*(e:ℝ) / log 2 ≤ G) (hw : w ≤ 2*(G:ℝ)^100) (i : Z) :
    (n i:ℝ) ≤ ceiling G := by
  have lp : 0 < log 2 := log_pos (by norm_num)
  apply (mul_le_mul_iff_left₀ lp).mp
  refine (local_volume (F := F) (n := n) i).trans ?_
  rw [vol]
  refine (mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ) ≤ (batch G:ℝ)*e)).trans ?_
  have b := mul_le_mul_of_nonneg_left ((div_le_iff₀ lp).mp big)
    (by positivity : 0 ≤ (batch G:ℝ) * (G:ℝ)^100)
  unfold ceiling
  convert b using 1 <;> ring

/-- Both cutoffs are eventually available. The constants depend only on e. -/
theorem thresholds {p : ℕ → ℕ} (he : 0 < e)
    (dc : Tendsto (fun G => (digits e d₀ G:ℝ) / batch G) atTop (𝓝 (1/(4*(e:ℝ)))))
    (wc : Tendsto (fun G => reserved S e d₀ (p G) G 0 / (G:ℝ)^100) atTop (𝓝 1)) :
    ∀ᶠ G : ℕ in atTop, fraction e ≤ (digits e d₀ G:ℝ)/batch G ∧
      2*(e:ℝ)/log 2 ≤ G ∧ reserved S e d₀ (p G) G 0 ≤ 2*(G:ℝ)^100 := by
  have h : fraction e < 1/(4*(e:ℝ)) :=
    one_div_lt_one_div_of_lt (by positivity) (by
      have : (0:ℝ) < e := by exact_mod_cast he
      linarith)
  filter_upwards [dc.eventually (le_mem_nhds h),wc.eventually (ge_mem_nhds (show (1:ℝ)<2 by norm_num)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*(e:ℝ)/log 2)),
    eventually_gt_atTop (0:ℕ)] with G d w g hg
  exact ⟨d,g,(div_le_iff₀ (by positivity : (0:ℝ) < (G:ℝ)^100)).mp w⟩

end

section
open Erdos366.AlignGate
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

/-- The cost inequality at fixed explicit sizes. There is no length premise. -/
def Concrete (P : WindowPrice.System F) (S : Shape) (A : Sites (𝓞 E) Z (batch G)) (D : ℕ)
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
          let c := fraction (finrank ℚ E)
          let B := ceiling G
          ∀ h : ℝ, 0 ≤ h → h ≤ marker G →
            ∀ C : ℝ, Ready D (finrank ℚ E) G C →
              Asymptotic.const model.U ((batch G:ℝ) * (rootSector t).mass *
                (h*finrank ℚ E*w*(1-Erdos366.VectorGate.rate S (Erdos366.SiteGate.offset G) (c*batch G)-
                  penalty (Erdos366.SiteGate.levels S) (Erdos366.SiteGate.offset G) B))) -
              Erdos366.ShadowGate.budget model.U t G C (fun _ => 1) ≤
                Erdos366.ReplaceGate.charge Δ (fun i y => Erdos366.RingGate.reduction A n
                  (basis (v ((k i).top y)))) h

theorem apply_lengths {P : WindowPrice.System F} {S : Shape}
    {A : Sites (𝓞 E) Z (batch G)}
    {M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E)}
    {L : β → Set (Fin (batch G) → 𝓞 E)} [∀ l, Fintype ↥(L l)] [∀ l, Nonempty ↥(L l)]
    {tag : β → Sector} {I : Sector} {t : Tree β Unit} {size w : ℝ} {n : Z → ℕ}
    (hg : 0 < G)
    (lo : ∀ i, fraction (finrank ℚ E) * (batch G:ℝ) ≤ n i)
    (hi : ∀ i, (n i:ℝ) ≤ ceiling G)
    (pkg : LowerTable P S 101 A D M L I t tag size n w) :
    Concrete P S A D M L I t tag size n w := by
  obtain ⟨Y,fy,ny,V,p,v,r,fo,la,ty,bo,pr,fit,run⟩ := pkg
  refine ⟨Y,fy,ny,V,p,v,r,fo,la,ty,bo,pr,fit,?_⟩
  intro place model agree Γ
  obtain ⟨k,b,Δ,st,wit,lit,im,go⟩ := run place model agree
  have he : 0 < finrank ℚ E := finrank_pos
  have big : 1 ≤ ceiling G :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast
      (show 1 ≤ batch G from Nat.cast_pos.mp (batch_pos G)))
      (one_le_pow₀ (by exact_mod_cast (show 1 ≤ G from hg)))
  have lim : ceiling G ≤ (⌈exp ((log G)^2)⌉₊:ℝ) * (G:ℝ)^(101:ℝ) := by
    rw [show (101:ℝ) = ((101:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact le_rfl
  exact ⟨k,b,Δ,st,wit,lit,im,go _ _ (by unfold fraction; positivity) lo big hi lim⟩

end

section
open Erdos366.AlignGate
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
def ConcreteRange [Fintype β] (P : WindowPrice.System F) (t : Tree β Unit) (S : Finset ℕ) (u : Tree β Unit) (D : ℕ) (K : ℝ) (d₀ p G : ℕ) (hb : 0 < batch G) :=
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
            Concrete P (outline t) (actual s hb δ h) D M L Erdos366.ShadowAngles.ambient u (sectorOf u)
              (reserved S (finrank ℚ E) d₀ p G j +
               lossFactor (nodes u) (finrank ℚ E) K S * (log G)^5)
              (lengths s H p b d) (reserved S (finrank ℚ E) d₀ p G j)

variable [IsTotallyComplex E] [IsGalois ℚ E]

theorem actual_lower (F : Type) [Field F] [NumberField F] [Fintype β] (S : Finset ℕ) (hs : PrimeSet S)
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
      3*bump (log G) ≤ (G:ℝ)^(-A) ∧
      0 < digits (finrank ℚ E) (denom t) G ∧ (denom t) ∣ digits (finrank ℚ E) (denom t) G ∧
      0 < G ∧ G ≤ x (denom t) (p G) G ∧ G ≤ y (denom t) G ∧
      (∀ j ≤ G, reserved S (finrank ℚ E) (denom t) (p G) G j =
        reserved S (finrank ℚ E) (denom t) (p G) G 0 - (j:ℝ) * (((denom t):ℝ) * log (p G))) ∧
      Ready (depth t) (finrank ℚ E) G A ∧
      ∃ (hb : 0 < batch G) (u : Tree β Unit),
        Erdos366.ShadowAngles.Matches (exp (-((log G)^4))) t u ∧ Separate u ∧ nodes u = nodes t ∧
        depth u = depth t ∧ share u = share t ∧ (∀ l, occurs l u ↔ occurs l t) ∧
        Centered (Erdos366.ShadowGate.radius G) (rootSector u) ∧ Ordered Erdos366.ShadowAngles.ambient u ∧
        ConcreteRange E P t S u (depth t) K (denom t) (p G) G hb := by
  obtain ⟨P,model,t,shp,sep,occ,lev,shares,least,K,ck,p,asym,ratio,hx,hy,initial,run⟩ :=
    prescribed_alignment E F S hs f hf h
  have he : 0 < finrank ℚ E := finrank_pos
  refine ⟨P,model,t,shp,sep,occ,lev,shares,least,K,ck,p,asym,ratio,hx,hy,initial,fun A => ?_⟩
  filter_upwards [run A 101,thresholds he ratio initial] with G sel cut
  obtain ⟨pr,out,split,err,pd,div,hG,gx,gy,linear,ready,hb,u,
    matched,su,n,du,sh,supp,cent,ord,range⟩ := sel
  refine ⟨pr,out,split,err,pd,div,hG,gx,gy,linear,ready,hb,u,
    matched,su,n,du,sh,supp,cent,ord,?_⟩
  obtain ⟨δ,one,bd,prep,M,hm,hm',data⟩ := range
  refine ⟨δ,one,bd,prep,M,hm,hm',?_⟩
  intro j hj H
  obtain ⟨L,n,len,lab,half,tot,det,lp,q,vol,fi,ne,built,table⟩ := data j hj
  have hd : 0 < denom t := by unfold denom; positivity
  have lo := lower (E := E) (j := j) hs pr hd (hG.trans_le gy) he cut.1
  have w : reserved S (finrank ℚ E) (denom t) (p G) G j ≤ 2*(G:ℝ)^100 := by
    rw [linear j hj]
    exact (sub_le_self _ (mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (log_nonneg (by exact_mod_cast pr.pos : (1:ℝ) ≤ p G))))).trans cut.2.2
  have hi := upper ((sum_size lab q).symm.trans vol) cut.2.1 w
  exact ⟨L,n,len,lab,half,tot,det,lp,q,vol,lo,hi,fi,ne,built,
    apply_lengths hG lo hi table⟩

end
end Erdos366.Length105

namespace Erdos366.Length105
open OAI.NumberTheory.Beal.Cone Erdos366.JointGate
set_option autoImplicit false
open Erdos366.FreshGate (ambient)
open Erdos366.SiteGate (Shape)
open Erdos366.RecursiveGate (Indexed)
/-- Optional boundary check for the canonical one-leaf tree. The source
requires positive depths, so this lemma is independent of actual_lower. -/
theorem unit_tip {J : Sector} (h : J ≤ ambient)
    {V : Type} (n : V → ℕ) (δ : ℝ) :
    Aligned Shape.tip δ J n (fun _ : Unit => J) (fun _ => n) (.leaf J ()) := by
  exact ⟨rfl,rfl,h,fun v => ⟨.leaf J (n v) h,rfl,trivial,Indexed.tip J (n v) h⟩⟩
end Erdos366.Length105

set_option pp.maxSteps 500000
set_option pp.deepTerms true
#check Erdos366.Length105.fraction
#print axioms Erdos366.Length105.fraction
#check Erdos366.Length105.ceiling
#print axioms Erdos366.Length105.ceiling
#check Erdos366.Length105.lower
#print axioms Erdos366.Length105.lower
#check Erdos366.Length105.local_volume
#print axioms Erdos366.Length105.local_volume
#check Erdos366.Length105.upper
#print axioms Erdos366.Length105.upper
#check Erdos366.Length105.thresholds
#print axioms Erdos366.Length105.thresholds
#check Erdos366.Length105.Concrete
#print axioms Erdos366.Length105.Concrete
#check Erdos366.Length105.apply_lengths
#print axioms Erdos366.Length105.apply_lengths
#check Erdos366.Length105.ConcreteRange
#print axioms Erdos366.Length105.ConcreteRange
#check Erdos366.Length105.actual_lower
#print axioms Erdos366.Length105.actual_lower
#check Erdos366.Length105.unit_tip
#print axioms Erdos366.Length105.unit_tip
#print Erdos366.Length105.Concrete
#print Erdos366.Length105.ConcreteRange
