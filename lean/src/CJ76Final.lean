import CJ76Terms
import Scope76

namespace Erdos366.ReadingGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange Erdos366.TapPrice
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}

/-- Typed expressions over the original assignment. Each internal node
specifies its own three groups, sectors and biadditive map. -/
inductive Circuit (Γ : Ctx T P) :
    ∀ (G : α → Type) [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)], Sector → Type 1 where
  | leaf {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
      {J : Sector} {x : ∀ i, P i → G i} (a : Floor Γ J x) : Circuit Γ G J
  | tree {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
      {β δ : Type} {t : Tree β δ} {z : β → ∀ i, P i → G i} {I : Sector}
      (ht : Ordered I t) (hz : Stocks Γ z t) (m : δ → ∀ i, G i →+ G i →+ G i) :
      Circuit Γ G (rootSector t)
  | larger {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
      {J I : Sector} (x : Circuit Γ G J) (h : J ≤ I) : Circuit Γ G I
  | hom {G H K : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
      [∀ i, Finite (H i)] [∀ i, AddCommGroup (H i)] [∀ i, Finite (K i)] [∀ i, AddCommGroup (K i)]
      {J : Sector} (x : Circuit Γ G J) (y : Circuit Γ H J) (m : ∀ i, G i × H i →+ K i) :
      Circuit Γ K J
  | gate {G H K : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
      [∀ i, Finite (H i)] [∀ i, AddCommGroup (H i)] [∀ i, Finite (K i)] [∀ i, AddCommGroup (K i)]
      {I B C J : Sector} (ib : B ≤ I) (ic : C ≤ I) (ij : J ≤ I) (sh : Shares B C J)
      (x : Circuit Γ G B) (y : Circuit Γ H C) (m : ∀ i, G i →+ H i →+ K i) :
      Circuit Γ K J

def interpret {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)] {J : Sector}
    (x : Circuit Γ G J) : Formula Γ G J := by
  induction x with
  | leaf a => exact leafTerm a
  | tree ht hz m => exact treeFormula hd ht hz m
  | larger _ h ih => exact widen ih h
  | hom _ _ m ih ik => exact linearPair ih ik m
  | gate ib ic ij sh _ _ m ih ik => exact joinGate hd ib ic ij sh ih ik m

inductive Row (Γ : Ctx T P) : Type 1 where
  | original (a : Request T P)
  | term {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)] {J : Sector} {h : ℝ}
      (x : Circuit Γ G J) (a : Erdos366.Projection.Test T G J h)

def decode {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop) : Row Γ → Reading Γ := by
  intro r
  cases r with
  | original a => exact ordinary Γ a
  | term x a => exact inspectTerm (interpret hd x) a

open Erdos366.BillGate

/-- Two well-defined charges, and an estimate on every independent choice.
Only their difference is passed to the standard part in Tally. -/
def Controlled {β : Type} (D₀ e G : ℕ) (t : Tree β Unit) (s : ℝ)
    (Γ : Ctx T P) (Δ : Ctx T Q) (j : ∀ i, Q i → P i) (rows : List (Reading Γ)) : Prop :=
  (∃! b, Bill rows Γ (fun _ => id) b) ∧ (∃! b, Bill rows Δ j b) ∧
  ∀ b c, Bill rows Γ (fun _ => id) b → Bill rows Δ j c → Tally D₀ e G t s (c - b)

/-- The second clause instantiates the first for a language with no semantic
inputs beyond the typed leaves, ordered gates and bounded tests. -/
def ListsAt {β : Type} (D₀ e G : ℕ) (t : Tree β Unit) (s : ℝ)
    (Γ : Ctx T P) (Δ : Ctx T Q) (j : ∀ i, Q i → P i) : Prop :=
  (∀ rows, Controlled D₀ e G t s Γ Δ j rows) ∧
    ∀ {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop) (q : List (Row Γ)),
      Controlled D₀ e G t s Γ Δ j (q.map (decode hd))

open Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowGate

theorem control_lists {β ι : Type} [Fintype ι] {D₀ e G : ℕ} {t : Tree β Unit} {s : ℝ}
    (he : 0 < e) (hb : 0 < batch G) (hd : depth t ≤ D₀)
    (hj : Centered (radius G) (rootSector t)) (hk : Fintype.card ι = batch G * e)
    (hs : 0 ≤ s) (ex : Γ.Ext Δ j)
    (m : Margin Γ Δ j (Erdos366.BaseChange.error u ι t (fun _ => s) (cap t G) (slack G))) :
    ListsAt D₀ e G t s Γ Δ j := by
  suffices all : ∀ rows, Controlled D₀ e G t s Γ Δ j rows from ⟨all,fun _ _ => all _⟩
  intro rows
  refine ⟨price_exists Γ.ext_refl rows,price_exists ex rows,?_⟩
  intro b c a v
  exact tally he hb hd hj hk hs (Erdos366.ReadingGate.perturb Γ.ext_refl ex m a v)

end
end Erdos366.ReadingGate

namespace Erdos366.ReadingGate
noncomputable section
open Erdos366.DriftGate Erdos366.LiteralGate Erdos366.Precision106
open Erdos366.Decay105
open Filter Real Erdos366.AlignGate Erdos366.Length105
open Erdos366.BillGate

set_option autoImplicit false
set_option maxHeartbeats 880000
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
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.SameGate

open Erdos366.RingGate Erdos366.ShadowHeight

open Erdos366.DigitMotion (letters)
open Erdos366.JointGate (Aligned)
open Erdos366.SiteGate (Shape offset levels)
open Erdos366.AgreeGate (penalty)
open OAI.NumberTheory.Transcendence.Arith WindowPrice
open Erdos366.WidthRange Erdos366.RingGate
open Erdos366.BatchGate (PrimeSet Places Split lengths)

/-- Finite shadow on the original arithmetic hypotheses, now also
controlling whole evaluated lists on the same copy at every scale. -/
theorem reading_cost (E : Type) [Field E] [NumberField E] (D : ℕ) :
    ∃ K, Control E K ∧ ∀ C : ℝ, ∀ᶠ G : ℕ in atTop, Ready D (finrank ℚ E) G C ∧
    ∀ (S : Finset ℕ) (q : ℕ), 0 < q → q ∉ S → log q ≤ 2*(log G)^3 →
    ∀ {Z : Type} [Fintype Z] (A : Sites (𝓞 E) Z (batch G)),
      (∀ σ : E →+* ℂ,
        ‖σ A.delta‖ ≤ (((∏ p ∈ insert q S, p^2) / 2 : ℕ) : ℝ) * Erdos366.RingGate.mass σ) →
    ∀ {β : Type} [Fintype β] {t : Tree β Unit} {I : Sector} (tag : β → Sector),
    depth t ≤ D → Centered (radius G) (rootSector t) → Ordered I t → labels tag t →
    ∀ (M : β → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
      (L : β → Set (Fin (batch G) → 𝓞 E)) [∀ l, Fintype ↥(L l)] [∀ l, Nonempty ↥(L l)]
      (a : β → ℝ),
    (∀ n i j (σ : E →+* ℂ), ‖σ (M n i j)‖ ≤ exp (3*(log G)^3)) →
    (∀ n, 0 ≤ a n) → (∀ n (b : ↥(L n)) j (σ : E →+* ℂ), ‖σ (b.val j)‖ ≤ exp (a n)) →
    let size := Erdos366.ShadowHeight.total a t +
      lossFactor (nodes t) (finrank ℚ E) K S * (log G)^5
    let U := background (fun n => ↥(L n)) tag
    let x := Erdos366.ImageGate.inputs M L
    let B := table A.pos A.delta (frame E)
    let F : Unit → Law (Fin (batch G) × Index E) := fun _ => coordinates B
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (V : Env Y) (p : Path U V)
      (v : Y → Vec (Fin (batch G) × Index E)) (r : Design),
      Form I (slack G) (cap t G) F x t p v ∧ Layout I (slack G) (cap t G) F r x t p v ∧
      V.Typed (rootSector t) v ∧
      (∀ y i (σ : E →+* ℂ), ‖σ (frame E (fun j => v y (i,j)))‖ ≤ exp size) ∧
      Priced (slack G) (cap t G) x t p v ∧
      (∃ n, Fits v n ∧ ∀ y y', Erdos366.Literal.encode (Fin (batch G) × Index E) n (v y) =
        Erdos366.Literal.encode (Fin (batch G) × Index E) n (v y') → v y = v y') ∧
      ∀ {α : Type} {u : Ultrafilter α} {T : Series u} {P : α → Type}
        [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)] (Γ : Ctx T P) (f : ∀ i, P i → Code L),
        Γ.Local (fun _ => U) f → AtZero Γ f →
        (∃ d : α → ℝ, Tendsto d (u : Filter α) atTop) →
        ∃ k : ∀ i, Copy (Γ.A i) Y, Same p f Γ k I (slack G) (cap t G) F r x t v ∧
          ∀ s : ℝ, 0 ≤ s → ∃ Δ : Ctx T (fun i => (k i).V),
            Estimate p Γ k x t v (fun _ => s) (cap t G) (slack G) f Δ ∧
            ZeroTap (rootSector t) Δ (fun i => v ∘ (k i).top) ∧
            Within p Γ k Δ (fun _ => s) t G C ∧
            (0 < s →
              let m := (batch G:ℝ) * (rootSector t).mass * (G:ℝ)^(-C)
              let z := netCost p Γ (fun _ => s) Δ
              (0 ≤ Asymptotic.st z / s ∧ Asymptotic.st z / s ≤ m) ∧
                ∀ l : List (Request T P), |Asymptotic.st (change Γ k Δ l) / s| ≤ m) ∧
            ListsAt D (finrank ℚ E) G t s Γ Δ (fun i => (k i).run.back) ∧
            let W := canonical Δ
            let a₀ := sample Δ (fun i => f i ∘ (k i).run.back)
            let z := sample Δ (fun i => B ∘ v ∘ (k i).top)
            Through W I t (fun n i w => transformed A M L n (a₀ i w n)) z (s*marker G) := by
  obtain ⟨K,ck,all⟩ := Erdos366.ShadowCheck.finite_shadows E D
  refine ⟨K,ck,fun C => ?_⟩
  filter_upwards [all C] with G h
  refine ⟨h.1,?_⟩
  intro S q hq ho small Z _ A bd β _ t I tag hd hj ord tags M L _ _ a hm ha hl size U x B F
  obtain ⟨Y,fy,ny,V,p,v,r,form,layout,typed,bound,pr,fit,apply⟩ :=
    h.2 S q hq ho small A bd tag hd hj ord tags M L a hm ha hl
  refine ⟨Y,fy,ny,V,p,v,r,form,layout,typed,bound,pr,fit,?_⟩
  intro α u T P fp np Γ f loc hz div
  obtain ⟨k,same,run⟩ := apply Γ f loc hz div
  refine ⟨k,same,fun s hs => ?_⟩
  obtain ⟨Δ,est,zero,within,reported,cong⟩ := run s hs
  refine ⟨Δ,est,zero,within,reported,?_,cong⟩
  have hk : Fintype.card (Fin (batch G) × Index E) = batch G * finrank ℚ E := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact congrArg (batch G * ·)
      ((finrank_eq_card_chooseBasisIndex ℤ (𝓞 E)).symm.trans (RingOfIntegers.rank E))
  let g := fun l (b : ↥(L l)) (ij : Fin (batch G) × Index E) =>
    (frame E).symm ((M l).mulVec b.val ij.1) ij.2
  obtain ⟨y,hy⟩ := finite_bounds g
  have hx := tagged_inputs tags g hy
  have sup := supplied_from_zero hz g t
  have hG : 4 ≤ log G := h.1.1
  have hS : 1 ≤ slack G := one_le_pow₀ (show 1 ≤ log G by linarith only [hG])
  have hH : 0 ≤ cap t G := by unfold cap marker; positivity
  have m := Erdos366.TapPrice.uniform same est.1 hS hH ord hx hs sup
  exact control_lists finrank_pos A.pos hd hj hk hs est.2.1 m

end
end Erdos366.ReadingGate
