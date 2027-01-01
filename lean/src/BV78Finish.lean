import BV78Arbitrary
namespace Erdos366.ImageGate
noncomputable section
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
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {β : Type}
open Erdos366.SameGate

open Erdos366.WidthRange Erdos366.RingGate
open Erdos366.BatchGate (PrimeSet Places Split lengths)
open OAI.NumberTheory.Transcendence.Arith

variable (E : Type) [Field E] [NumberField E]

/-- Same arithmetic parameters and integer digit budgets. The cost
and literal quotient assertions now hold for one and the same output. -/
def ImageRange [Fintype β] (S : Finset ℕ) (u : Tree β Unit) (D : ℕ) (K : ℝ) (d₀ p G : ℕ) (hb : 0 < batch G) :=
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
            Presented (actual s hb δ h) D M L Erdos366.ShadowAngles.ambient u (sectorOf u)
              (reserved S (finrank ℚ E) d₀ p G j +
               lossFactor (nodes u) (finrank ℚ E) K S * (log G)^5) (∀ l, occurs l u)

theorem on_range [Fintype β] {S : Finset ℕ} {u : Tree β Unit}
    {D d₀ p G : ℕ} {K A : ℝ} {hb : 0 < batch G}
    (h : Simultaneous E S u D K A d₀ p G hb) :
    ImageRange E S u D K d₀ p G hb := by
  obtain ⟨δ,one,bd,prep,M,hm,hm',range⟩ := h
  refine ⟨δ,one,bd,prep,M,hm,hm',?_⟩
  intro j hj H
  obtain ⟨L,n,len,lab,half,tot,det,lp,fi,ne,built⟩ := range j hj
  refine ⟨L,n,len,lab,half,tot,det,lp,fi,ne,?_⟩
  apply present _ M L det
  obtain ⟨Y,fy,ny,V,pth,v,r,fo,la,ty,bo,pr,run,_⟩ := built
  refine ⟨Y,fy,ny,V,pth,v,r,fo,la,ty,bo,pr,?_⟩
  intro α w T P _ _ Γ f lc sup
  obtain ⟨uni,_,cov⟩ := run Γ f lc sup
  exact ⟨uni,cov⟩

variable [IsTotallyComplex E] [IsGalois ℚ E]

/-- The joint construction with realized comparison at every finite
ring image, on the original leaves of each extension. -/
theorem image_batch [Fintype β] (S : Finset ℕ) (hs : PrimeSet S)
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
        ImageRange E S u (depth t) K (denom t) (p G) G hb := by
  obtain ⟨K,ck,p,asym,ratio,hx,hy,initial,all⟩ := same_batch E S hs t ht
  refine ⟨K,ck,p,asym,ratio,hx,hy,initial,fun A => ?_⟩
  filter_upwards [all A] with G h
  obtain ⟨pr,out,split,err,pos,div,hG,gx,gy,linear,ready,hb,u,
    matched,sep,n,d,sh,supp,cent,ord,run⟩ := h
  exact ⟨pr,out,split,err,pos,div,hG,gx,gy,linear,ready,hb,u,
    matched,sep,n,d,sh,supp,cent,ord,on_range E run⟩

end
end Erdos366.ImageGate
