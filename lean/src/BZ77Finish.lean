import BZ77Path
import BY78Finish
namespace Erdos366.DriftGate
noncomputable section
open Erdos366.LiteralGate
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

/-- A finite condition implying the required comparison of two scales.
Since the depth is fixed, it holds eventually on the very same packets. -/
theorem fit_padding {G D : ℕ} (pos : 0 < G) (hg : 4 ≤ log G) (hd : 40*D ≤ G) :
    exp (-((log G)^4)) ≤ 1/64 ∧
    40*(D:ℝ)*exp (-((log G)^4)) ≤ exp (-((log G)^2)) := by
  have s : 16 ≤ (log G)^2 := by nlinarith
  have t : (log G)^2 ≤ (log G)^4/2 := by nlinarith [sq_nonneg ((log G)^2-2)]
  have a : 64 ≤ (log G)^4 := by nlinarith
  constructor
  · rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp ((log G)^4)])
  · have g : 40*(D:ℝ) ≤ (G:ℝ) := by exact_mod_cast hd
    have h := mul_le_mul_of_nonneg_right g (exp_pos (-((log G)^4))).le
    apply h.trans
    conv_lhs => lhs;rw [← exp_log (show (0:ℝ) < G by exact_mod_cast pos)]
    rw [← exp_add,exp_le_exp]
    nlinarith

/-- The scale is quantified after the tree. At each leaf the product set
is nonempty, with both quantitative and set bounds. -/
def Downward (G : ℕ) (u : Tree β Unit) (f : β → ℕ) : Prop :=
  let η := exp (-((log G)^4))
  let ε := exp (-((log G)^2))
  Envelopes η u ∧ 40*depth u*η ≤ ε ∧
  ∀ i, let c := 1 / (2:ℝ) ^ f i
       (factors i u).Nonempty ∧
       (∀ p ∈ factors i u, 0 < p ∧ |log (p/c)| ≤ 40*f i*η) ∧
       ∀ κ : ℝ, 0 < κ → ∀ L H : ℝ, 0 < L → ∀ J : Set ℝ, J ⊆ Set.Icc L H →
         requested u i κ J ⊆ markerBand κ c L H ε

theorem down_tree {G : ℕ} {t u : Tree β Unit} {f : β → ℕ}
    (matches' : Erdos366.ShadowAngles.Matches (exp (-((log G)^4))) t u)
    (hj : Centered (Erdos366.ShadowGate.radius G) (rootSector u))
    (ord : Ordered ambient u) (sep : Separate u) (occ : ∀ i, occurs i u)
    (lev : ∀ i, level u i = f i) (hη : exp (-((log G)^4)) ≤ 1/64)
    (pad : 40*depth u*exp (-((log G)^4)) ≤ exp (-((log G)^2))) :
    Downward G u f := by
  have w : Window (Erdos366.ShadowGate.radius G) (rootSector u) := by
    refine ⟨0,0,?_,?_⟩ <;> simp [hj.1,hj.2]
  have e := all_envelopes (exp_pos _) hη matches' ord w
  refine ⟨e,pad,fun i => ⟨(path_exists e).mpr (occ i),?_,?_⟩⟩
  · intro p hp
    simpa only [share,lev] using path_bound e sep hp
  · intro κ hk L H hl J hJ
    simpa only [share,lev] using cover_interval (i := i) e sep (exp_pos _).le pad hk hl hJ

variable (E : Type) [Field E] [NumberField E]


variable {F : Type} [Field F] [NumberField F]

variable [IsTotallyComplex E] [IsGalois ℚ E]

/-- Downward interval coverage and the two price bounds on the same tree.
No marked jet conclusion is assumed or asserted. -/
theorem marked_intervals (F : Type) [Field F] [NumberField F] [Fintype β] (S : Finset ℕ) (hs : PrimeSet S)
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
        Downward G u f ∧ SaturatedRange E P A t S u (depth t) K (denom t) (p G) G hb := by
  obtain ⟨P,model,t,shp,sep,occ,lev,shares,least,K,ck,p,asym,ratio,hx,hy,initial,run⟩ :=
    raw_saturation E F S hs f hf h
  refine ⟨P,model,t,shp,sep,occ,lev,shares,least,K,ck,p,asym,ratio,hx,hy,initial,fun A => ?_⟩
  filter_upwards [run A,eventually_ge_atTop (40*depth t)] with G sel big
  obtain ⟨pr,out,split,err,pd,div,hG,gx,gy,linear,ready,hb,u,
    matched,su,n,du,sh,supp,cent,ord,range⟩ := sel
  obtain ⟨hη,pad⟩ := fit_padding hG ready.1 big
  have eq := (Erdos366.SameGate.transport matched sep).2.2.2
  have down : Downward G u f :=
    down_tree matched cent ord su (fun i => (supp i).mpr (occ i))
      (fun i => by rw [eq,lev]) hη (by rw [du]; exact pad)
  exact ⟨pr,out,split,err,pd,div,hG,gx,gy,linear,ready,hb,u,
    matched,su,n,du,sh,supp,cent,ord,down,range⟩

end
end Erdos366.DriftGate
