import BZ77Finish
import Systems
import Letters105
namespace Erdos366.UnderMarkers
noncomputable section
open Erdos366.DriftGate Erdos366.LiteralGate Erdos366.Precision106
open Erdos366.Decay105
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
section

variable {E : Type} [Field E] [NumberField E] {Z : Type} [Fintype Z]
  {G D : ℕ} [Fintype β]


open Erdos366.DigitMotion (letters)
open Erdos366.JointGate (Aligned)
open Erdos366.SiteGate (Shape offset levels)
open Erdos366.AgreeGate (penalty)
open OAI.NumberTheory.Transcendence.Arith WindowPrice

variable {F : Type} [Field F] [NumberField F]


/-- A single table, chosen before any of the added readings.
The additional comparison is for every extension of the original
letter context, or directly for individually typed and tapped scalars. -/
def Persistent (P : WindowPrice.System F) (a : ℝ) (A : Sites (𝓞 E) Z (batch G)) (D : ℕ)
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

    (∀ {K : Type} [Field K] [NumberField K] {place : FinPlace K} {κ : ℝ}
      (model : ScaledModel place κ) {W : model.ι → Type}
      [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]
      (Ξ : Ctx model.series W) (j : ∀ i, W i → Code L),
      ((letters model.series tag (fun n => ↥(L n))).Ext Ξ j ∨
        (∀ l m, Ξ.Typed (tag l) (X := fun _ => 𝓞 E) (fun i x => (j i x l).val m) ∧
          Ξ.At (X := fun _ => 𝓞 E) 0 (fun i x => (j i x l).val m))) →
      Charged A M p I r t v Ξ j D) ∧
    Scales p I op r x t v D (finrank ℚ E) G ∧
    ∀ (place : FinPlace F) (model : ScaledModel place 0), model.testPrice.SameTaps P.C →
      let Γ := letters model.series tag (fun l => ↥(L l))
      ∃ k : ∀ i, Copy (Γ.A i) Y,
        Same p (fun _ => id) Γ k I (slack G) (cap t G) op r x t v ∧
        ∃ Δ : Ctx model.series (fun i => (k i).V),
          Estimate p Γ k x t v (fun _ => 1) (cap t G) (slack G) (fun _ => id) Δ ∧
          (∀ C : ℝ, Ready D (finrank ℚ E) G C → Within p Γ k Δ (fun _ => 1) t G C) ∧
          LiteralRates D (finrank ℚ E) G 1 p I op x t v Γ (fun _ => id) k Δ ∧
          ImageRates A D M I t v Γ (fun _ => id) k Δ 1 ∧
          ZeroTap (rootSector t) Δ (fun i => v ∘ (k i).top) ∧
          ∀ h : ℝ, 0 ≤ h → h ≤ marker G →
            let y := fun i => v ∘ (k i).top
            let q := Erdos366.ReplaceGate.charge Δ (fun i z =>
              Erdos366.RingGate.reduction A n (basis (y i z))) h
            let l := toll Δ y h
            Erdos366.Literal.charge (one_tap model.series (fun i => (k i).V) h) Δ (fun _ => id) y = l ∧
            q ≤ l ∧ Compared (batch G) (rootSector t) (h*finrank ℚ E*w) ((G:ℝ)^(-a)) q l

theorem extend_table {P : WindowPrice.System F}
    {A : Sites (𝓞 E) Z (batch G)}
    {M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E)}
    {L : β → Set (Fin (batch G) → 𝓞 E)} [∀ l, Fintype ↥(L l)] [∀ l, Nonempty ↥(L l)]
    {tag : β → Sector} {I : Sector} {t : Tree β Unit} {size w : ℝ} {n : Z → ℕ}
    {a : ℝ} (hg : 4 ≤ log G) (hd : depth t ≤ D)
    (hj : Centered (radius G) (rootSector t)) (ht : Ordered I t)
    (tagged : labels tag t)
    (sat : Saturated P a A D M L I t tag size n w) :
    Persistent P a A D M L I t tag size n w := by
  obtain ⟨Y,fy,ny,V,p,v,r,fo,la,ty,bo,pr,fit,scales,prices⟩ := sat
  refine ⟨Y,fy,ny,V,p,v,r,fo,la,ty,bo,pr,fit,?_,scales,prices⟩
  intro K _ _ place κ model W _ _ Ξ j h
  let g := fun l (a : ↥(L l)) (ij : Fin (batch G) × Index E) =>
    (frame E).symm ((M l).mulVec a.val ij.1) ij.2
  obtain ⟨a₀,hg'⟩ := finite_bounds g
  have hx := tagged_inputs tagged g hg'
  have old : Ξ.Local (fun _ => background (fun n => ↥(L n)) tag) j ∧ AtZero Ξ j := by
    rcases h with ex|coords
    · obtain ⟨_,lc,hz,_⟩ := raw_floor model.series tag g t
      unfold AtZero at hz
      have hj₀ := Ctx.At.ext hz ex
      exact ⟨lc.ext ex,hj₀⟩
    · exact Erdos366.RawLetters.from_coordinates coords
  have sup := supplied_from_zero old.2 g t
  refine cofinal_charge (model_sequence model) A M hg hd hj ht hx la old.1 sup (.inl old.2) ?_
  obtain ⟨k,sq,run⟩ := scales Ξ j old.1 sup
  refine ⟨k,sq,fun d hp => ?_⟩
  obtain ⟨Δ,c,_,all⟩ := run d hp
  refine ⟨Δ,c,fun C ok => ⟨all C ok,?_⟩⟩
  rintro s hs rfl
  exact reported hs (all C ok)

end
section
open Erdos366.JointGate (Aligned)
open Erdos366.WidthRange Erdos366.RingGate
open Erdos366.BatchGate (PrimeSet Places Split lengths)
open OAI.NumberTheory.Transcendence.Arith

variable (E : Type) [Field E] [NumberField E]


variable {F : Type} [Field F] [NumberField F]

def PersistentRange [Fintype β] (P : WindowPrice.System F) (a : ℝ) (t : Tree β Unit) (S : Finset ℕ) (u : Tree β Unit) (D : ℕ) (K : ℝ) (d₀ p G : ℕ) (hb : 0 < batch G) :=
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
            Persistent P a (actual s hb δ h) D M L Erdos366.ShadowAngles.ambient u (sectorOf u)
              (reserved S (finrank ℚ E) d₀ p G j +
               lossFactor (nodes u) (finrank ℚ E) K S * (log G)^5)
              (lengths s H p b d) (reserved S (finrank ℚ E) d₀ p G j)

theorem reuse_widths [Fintype β] {P : WindowPrice.System F} {a : ℝ}
    {t u : Tree β Unit} {S : Finset ℕ} {D G d₀ p : ℕ} {K : ℝ} {hb : 0 < batch G}
    (hg : 4 ≤ log G) (hd : depth u ≤ D)
    (hj : Centered (radius G) (rootSector u)) (ht : Ordered Erdos366.ShadowAngles.ambient u)
    (s : SaturatedRange E P a t S u D K d₀ p G hb) :
    PersistentRange E P a t S u D K d₀ p G hb := by
  obtain ⟨δ,one,bd,prep,M,hm,hm',data⟩ := s
  refine ⟨δ,one,bd,prep,M,hm,hm',?_⟩
  intro j hj' H
  obtain ⟨L,n,len,lab,half,tot,det,lp,q,vol,lo,hi,fi,ne,built,sat⟩ := data j hj'
  exact ⟨L,n,len,lab,half,tot,det,lp,q,vol,lo,hi,fi,ne,built,
    extend_table hg hd hj ht q.2.1 sat⟩

variable [IsTotallyComplex E] [IsGalois ℚ E]

theorem reuse_packets (F : Type) [Field F] [NumberField F] [Fintype β] (S : Finset ℕ) (hs : PrimeSet S)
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
        Downward G u f ∧ PersistentRange E P A t S u (depth t) K (denom t) (p G) G hb := by
  obtain ⟨P,model,t,shp,sep,occ,lev,shares,least,K,ck,p,asym,ratio,hx,hy,initial,run⟩ :=
    marked_intervals E F S hs f hf h
  refine ⟨P,model,t,shp,sep,occ,lev,shares,least,K,ck,p,asym,ratio,hx,hy,initial,fun A => ?_⟩
  filter_upwards [run A] with G sel
  obtain ⟨pr,out,split,err,pd,div,hG,gx,gy,linear,ready,hb,u,
    matched,su,n,du,sh,supp,cent,ord,down,range⟩ := sel
  exact ⟨pr,out,split,err,pd,div,hG,gx,gy,linear,ready,hb,u,
    matched,su,n,du,sh,supp,cent,ord,down,reuse_widths E ready.1 du.le cent ord range⟩

end
end
end Erdos366.UnderMarkers
#check Erdos366.UnderMarkers.Persistent
#print axioms Erdos366.UnderMarkers.Persistent
#check Erdos366.UnderMarkers.extend_table
#print axioms Erdos366.UnderMarkers.extend_table
#check Erdos366.UnderMarkers.PersistentRange
#print axioms Erdos366.UnderMarkers.PersistentRange
#check Erdos366.UnderMarkers.reuse_widths
#print axioms Erdos366.UnderMarkers.reuse_widths
#check Erdos366.UnderMarkers.reuse_packets
#print axioms Erdos366.UnderMarkers.reuse_packets
#print Erdos366.UnderMarkers.Persistent
#print Erdos366.UnderMarkers.PersistentRange
