import BX78Fresh
namespace Erdos366.AlignGate
open Erdos366.BillGate
open Erdos366.JointGate (Aligned)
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

open Erdos366.AgreeGate (Batch)
open Erdos366.ImageGate Erdos366.SameGate
variable {β : Type}
open Erdos366.SameGate

open Erdos366.WidthRange Erdos366.RingGate
open Erdos366.BatchGate (PrimeSet Places Split lengths)
open OAI.NumberTheory.Transcendence.Arith

variable (E : Type) [Field E] [NumberField E]


variable {F : Type} [Field F] [NumberField F]

/-- Retain the choices in BillRange and give the layout, the exact volume
and the family of lower estimates for those same letters and sites. -/
def AlignedRange [Fintype β] (P : WindowPrice.System F) (R : ℝ) (t : Tree β Unit) (S : Finset ℕ) (u : Tree β Unit) (D : ℕ) (K : ℝ) (d₀ p G : ℕ) (hb : 0 < batch G) :=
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
          ∃ (_ : ∀ l, Fintype ↥(L l)) (_ : ∀ l, Nonempty ↥(L l)),
            Billed (actual s hb δ h) D M L Erdos366.ShadowAngles.ambient u (sectorOf u)
              (reserved S (finrank ℚ E) d₀ p G j +
               lossFactor (nodes u) (finrank ℚ E) K S * (log G)^5) (∀ l, occurs l u) ∧
            LowerTable P (outline t) R (actual s hb δ h) D M L Erdos366.ShadowAngles.ambient u (sectorOf u)
              (reserved S (finrank ℚ E) d₀ p G j +
               lossFactor (nodes u) (finrank ℚ E) K S * (log G)^5)
              (lengths s H p b d) (reserved S (finrank ℚ E) d₀ p G j)

theorem align_range [Fintype β] {S : Finset ℕ} {t u : Tree β Unit}
    {P : WindowPrice.System F} {K R : ℝ} {d₀ p G D : ℕ} {hb : 0 < batch G}
    (system : UniformRing P (outline t) R G)
    (hg : 4 ≤ log G) (hd : depth u ≤ D) (pos : 0 < depth u)
    (m : Matches (Erdos366.SiteGate.offset G) t u)
    (sep : Separate u) (all : ∀ i, occurs i u) (sum : ∑ i, share u i = 1)
    (hj : Centered (Erdos366.ShadowGate.radius G) (rootSector u))
    (ord : Ordered Erdos366.ShadowAngles.ambient u)
    (pkg : BillRange E S u D K d₀ p G hb) :
    AlignedRange E P R t S u D K d₀ p G hb := by
  obtain ⟨δ,one,bd,prep,M,hm,hm',range⟩ := pkg
  refine ⟨δ,one,bd,prep,M,hm,hm',?_⟩
  intro j hj' H
  obtain ⟨L,n,len,lab,half,tot,det,lp,fi,ne,built⟩ := range j hj'
  have q := aligned m ord sep (tags sep (sectorOf u) (fun _ _ => rfl)) half all pos
  have vol := volume lp sum
  exact ⟨L,n,len,lab,half,tot,det,lp,q,vol,fi,ne,built,
    fresh_lower hg hd hj system q lab vol built⟩

variable [IsTotallyComplex E] [IsGalois ℚ E]

/-- The positive leaf depths in the paper give a nontrivial tree.
The shape is fixed before taking the cutoff in the uniform ring theorem.
The arithmetic choices serve all models with the same tap prices. -/
theorem prescribed_alignment (F : Type) [Field F] [NumberField F] [Fintype β] (S : Finset ℕ) (hs : PrimeSet S)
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
    ∀ A R : ℝ, ∀ᶠ G in atTop, (p G).Prime ∧ p G ∉ S ∧ Split E (p G) ∧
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
        AlignedRange E P R t S u (depth t) K (denom t) (p G) G hb := by
  obtain ⟨P,model,systems⟩ := zero_system F
  obtain ⟨t,sep,occ,lev,shares,least,K,ck,p,asym,ratio,hx,hy,initial,run⟩ :=
    prescribed_bill E S hs f h
  obtain ⟨i,_,hi⟩ := deepest t sep
  have pos : 0 < depth t := by rw [← hi,lev]; exact hf i
  refine ⟨P,model,t,Erdos366.AlignGate.height t,sep,occ,lev,shares,least,K,ck,p,asym,ratio,hx,hy,initial,fun A R => ?_⟩
  filter_upwards [run A, systems (outline t) R] with G sel system
  obtain ⟨pr,out,split,err,pd,div,hG,gx,gy,linear,ready,hb,u,
    matched,su,n,d,sh,supp,cent,ord,range⟩ := sel
  have mass : ∑ i, share u i = 1 := by rw [sh]; simp_rw [shares]; exact h
  exact ⟨pr,out,split,err,pd,div,hG,gx,gy,linear,ready,hb,u,
    matched,su,n,d,sh,supp,cent,ord,align_range E system ready.1 d.le (d.symm ▸ pos) matched
      su (fun j => (supp j).mpr (occ j)) mass cent ord range⟩

end
end Erdos366.AlignGate
