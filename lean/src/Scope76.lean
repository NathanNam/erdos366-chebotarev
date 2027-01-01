import CI77Page
namespace Erdos366.ShadowCheck
noncomputable section
open Erdos366.DriftGate Erdos366.LiteralGate Erdos366.Precision106
open Erdos366.Decay105
open Filter Real Erdos366.AlignGate Erdos366.Length105
open Erdos366.BillGate

set_option autoImplicit false
set_option maxHeartbeats 410000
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

/-- Restricted finite shadows. The tree and arithmetic data obey the
bounds from the packet construction. All finite nonempty letter sets
under the height bound are allowed. Requests here have original ports. -/
theorem finite_shadows (E : Type) [Field E] [NumberField E] (D : ℕ) :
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
            let W := canonical Δ
            let a₀ := sample Δ (fun i => f i ∘ (k i).run.back)
            let z := sample Δ (fun i => B ∘ v ∘ (k i).top)
            Through W I t (fun n i w => transformed A M L n (a₀ i w n)) z (s*marker G) := by
  obtain ⟨K,ck,all⟩ := Erdos366.Precision106.arbitrary_precision E D
  refine ⟨K,ck,fun C => ?_⟩
  filter_upwards [all C] with G h
  refine ⟨h.1,?_⟩
  intro S q hq ho small Z _ A bd β _ t I tag hd hj ord tags M L _ _ a hm ha hl size U x B F
  obtain ⟨Y,fy,ny,V,p,v,r,form,layout,typed,bound,pr,fit,apply⟩ :=
    h.2 S q hq ho A bd tag hd hj ord tags M L a hm ha hl
  refine ⟨Y,fy,ny,V,p,v,r,form,layout,typed,?_,pr,fit,?_⟩
  · intro y i σ
    apply le_trans (bound y i σ)
    apply Real.exp_le_exp.mpr
    have hg : 1 ≤ log G := le_trans (by norm_num : (1:ℝ) ≤ 4) h.1.1
    have est := Erdos366.SameGate.polylog (e := finrank ℚ E) (nodes t) S ck.pos hg small
    have nn : 0 ≤ ((nodes t:ℝ)+1) * (3*(log G)^3) :=
      mul_nonneg (by positivity) (mul_nonneg (by norm_num) (pow_nonneg (by linarith only [hg]) _))
    dsimp only [size]
    linarith only [nn, est]
  intro α u T P fp np Γ f loc hz div
  obtain ⟨k,same,run⟩ := (apply Γ f loc hz).2 div
  refine ⟨k,same,fun s hs => ?_⟩
  obtain ⟨Δ,est,cost,cong,_⟩ := run s hs
  have within := cost C h.1
  exact ⟨Δ,est,Erdos366.LiteralGate.zero_of_estimate est,within,
    fun pos => Erdos366.ShadowGate.reported pos within,cong⟩

end
end Erdos366.ShadowCheck
#print axioms Erdos366.ShadowCheck.finite_shadows
