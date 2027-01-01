import SK979End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {D : Type} [Fintype D] {N : ℕ}
set_option maxHeartbeats 30000000
set_option maxRecDepth 74000

theorem uniformQuery1001
    (l : Fin (N+1) → D → ℝ) (R r₀ F B C : ℝ)
    (hi : ∀ k : Fin N, Function.Injective (l k.succ))
    (hr : 0 < R) (h₀ : 0 < r₀) (hf : 0 ≤ F) (hb : F ≤ B)
    (hB : R * Fintype.card D / r₀ ≤ B) (hR : R ≤ B*r₀)
    (horder : ∀ i, StrictMono fun k => l k i) (hl : ∀ k i, 2*r₀ ≤ l k i) :
    ∀ᶠ S : ℝ in atTop,
    ∀ (K : Type) [Field K] [NumberField K] (v : FinPlace K) (κ : ℝ)
      (L : ScaledModel v κ) [WindowLaws L] [Bose] (I : Sector) (X : L.ι → Type)
      [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] (A : ∀ j, Env (X j)),
   
    ∀ θ H : ℝ, (N:ℝ)*S + F ≤ θ → θ ≤ C*S → S^2 - C*S ≤ H →
    ∀ δ : Fin (N+1) → D → ℝ, (∀ k i, |δ k i| ≤ B*r₀) →
    ∀ h : Fin N → D → ℝ, (∀ k i, h k i ≤ clock967 θ S k.castSucc + (B-F)) →
    let a := bed967 (N:=N) θ S F
    let T := drop967 (N:=N) θ S H
    ∀ (base : Read L.series A)
    (z : Fin (N+1) → D → ∀ j, X j → L.R j)
    (x : Fin N → D → ∀ j, X j → L.R j)
    (M : Fin N → L.I → Matrix D D L.B),
    (∀ k i, ∀ᶠ j in L.U, (A j).Typed (Cut.full I).I (z k i j)) →
    (∀ k i, ∀ᶠ j in L.U, (A j).Typed (Cut.full I).I (x k i j)) →
    (∀ k, ∀ᶠ m in L.u, ∀ t i, (L.lab m).av (M k m t i) ≤
      exp (-(safe936 ((coeff962 l δ T) k.succ) R t i/L.b m))) →
    (∀ k : Fin N, ∀ᶠ j in L.U, ∀ t s, z k.castSucc t j s = x k t j s +
      ∑ i, L.red j (M k j.1 t i) * z k.succ i j s) →
    (demand944 (Cut.full I) A (z (Fin.last N)) (fun _ => rise 0 (a (Fin.last N)) (Set.Ici r₀)) ≤ base) →
    (∀ k : Fin N, demand944 (Cut.full I) A (x k)
      (supplied939 (l k.castSucc) (l k.succ) (h k) ((coeff962 l δ T) k.succ)
        R r₀ (a k.castSucc) (a k.succ)) ≤ base) →
    (base ⊔ demand944 (Cut.full I) A (z 0)
      (fun i r => max 0 (H - coeff962 l δ T 0 i/r))).UB base
      (Asymptotic.const L.U (I.mass * (Fintype.card D *
        ((2:ℝ) * ((N+1:ℕ):ℝ) * (4*(4*B)^2/S)) - ∑ k, ∑ i, δ k i/l k i)) +
      ∑ i, toll L I (baseline952 H (fun k => height961 h a k i) (fun k => T k*l k i))) := by
  filter_upwards [scales969 C B hf hb N,uniform968 l h₀ (hf.trans hb) hR hl]
    with S hscale hu K iK iN v κ L iW iB I X iF iX A θ H ht hc hh δ hd h hh' a T base z x M hz hx hm he htail hsup
  obtain ⟨hp,hstep,hhead⟩ := hscale θ H ht hc hh
  obtain ⟨hS,hsep⟩ := hu
  obtain ⟨hw₀,hw,hg⟩ := hsep δ hd θ H hstep hhead
  obtain ⟨ha,hT⟩ := margins967 hf (by linarith only [hf,hb,hS] : 0 ≤ S) ht hstep
  exact joint966 I A base z x hz hx l δ h a T R r₀ H B S hi hr h₀ hp ha
    (tops969 h hf hh') hB (gaps967 hf hb) hd hR hS hT (fun k => step967 k) horder
    (fun k i => (show r₀ ≤ 2*r₀ by linarith only [h₀]).trans (hl k i))
    hw₀ hw hg M hm he htail hsup

theorem uniformInputs1001
    (l : Fin (N+1) → D → ℝ) (R r₀ α c : ℝ) (hr : 0 < R) (h₀ : 0 < r₀)
    (ha : 0 ≤ α) (hc : 0 < c) (hl : ∀ k i, r₀ ≤ l k i) :
    let F := reserve977 α R r₀ (Fintype.card D)
    ∀ᶠ S : ℝ in atTop,
    ∀ (K : Type) [Field K] [NumberField K] (v : FinPlace K) (κ : ℝ)
      (L : ScaledModel v κ) [WindowLaws L] (I : Sector) (X : L.ι → Type)
      [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] (A : ∀ j, Env (X j)),
    ∀ θ : ℝ, (N:ℝ)*S+F ≤ θ →
    ∀ h : Fin N → D → ℝ, (∀ k i, |h k i - clock967 θ S k.castSucc| ≤ α) →
    let a := bed967 (N:=N) θ S F
    ∀ (J : Type) [Fintype J] (base : Read L.series A)
      (f : Fin N → D → ∀ j, X j → L.R j)
      (n : Fin (N+1) → D → ∀ j, X j → L.R j)
      (y : Fin N → D → J → ∀ j, X j → L.R j)
      (e : Fin N → D → J → L.I → L.B),
    (∀ k i, ∀ᶠ j in L.U, (A j).Typed (Cut.full I).I (f k i j)) →
    (∀ k i, ∀ᶠ j in L.U, (A j).Typed (Cut.full I).I (n k i j)) →
    (∀ k i s, ∀ᶠ j in L.U, (A j).Typed (Cut.full I).I (y k i s j)) →
    (∀ k i, ∀ᶠ m in L.u, ∀ s, (L.lab m).av (e k i s m) ≤ exp (-(c*S/L.b m))) →
    (∀ (k : Fin N) i, Read.tap (up (clock967 θ S k.castSucc - α)) (f k i) ≤ base) →
    (∀ k i, Read.tap (up (height961 h a k i)) (n k i) ≤ base) →
    (∀ (k : Fin N) i s, Read.tap (up (clock967 θ S k.castSucc - α)) (y k i s) ≤ base) →
    (∀ k, demand944 (Cut.full I) A (f k)
      (fun i => rise 0 (h k i) (Set.Ico (l k.castSucc i) (l k.succ i))) ≤ base) →
    let x := fun k : Fin N => input976 (f k) (n k.castSucc) (e k) (y k)
    (demand944 (Cut.full I) A (n (Fin.last N))
      (fun _ => rise 0 (a (Fin.last N)) (Set.Ici r₀)) ≤ base) ∧
    (∀ k : Fin N, ∀ w : D → ℝ, demand944 (Cut.full I) A (x k)
      (supplied939 (l k.castSucc) (l k.succ) (h k) w R r₀ (a k.castSucc) (a k.succ)) ≤ base) := by
  intro F
  filter_upwards [eventually_ge_atTop (0:ℝ),error977 l α c hc] with
    S hs hu K iK iN v κ L iW I X iF iX A θ ht h hh a J inst base f n y e hf hn hy he hft hnt hyt hw x
  have hf' : 0 ≤ F := (margins977 ha hr h₀ (Fintype.card D)).1
  have ha' : ∀ k, 0 ≤ a k := (margins967 hf' hs ht (le_refl (θ+S))).1
  constructor
  · apply tail971 (Cut.full I) A base _ (hn _) (ha' _) h₀
    intro i
    simpa only [height961,Fin.lastCases_last] using hnt (Fin.last N) i
  intro k w
  refine supply976 (Cut.full I) A (f k) (n k.castSucc) (e k) (y k) base
    (l k.castSucc) (l k.succ) (h k) w R r₀ (a k.castSucc) (a k.succ)
    (clock967 θ S k.castSucc - α) hr h₀ (ha' _) (hl _) (fun i => h₀.trans_le (hl _ i))
    (level977 k _).le (fun i => ?_) (hf k) (hn _) (hy k) (fun _ _ => c*S)
    (fun _ _ => hu.1) (fun i _ => hu.2 k i _ _ (hh k i) (h₀.le.trans (hl _ i)))
    (he k) (hft k) ?_ (hyt k) (hw k)
  · linarith only [(abs_le.mp (hh k i)).1]
  intro i
  simpa only [height961,Fin.lastCases_castSucc] using hnt k.castSucc i

theorem uniformMixed1001
    (l : Fin (N+1) → D → ℝ) (R r₀ α c C : ℝ)
    (hi : ∀ k : Fin N, Function.Injective (l k.succ))
    (hr : 0 < R) (h₀ : 0 < r₀) (ha : 0 ≤ α) (hc : 0 < c)
    (horder : ∀ i, StrictMono fun k => l k i) (hl : ∀ k i, 2*r₀ ≤ l k i) :
    let F := reserve977 α R r₀ (Fintype.card D)
    let B := width977 α R r₀ (Fintype.card D)
    ∀ᶠ S : ℝ in atTop,
    ∀ (K : Type) [Field K] [NumberField K] (v : FinPlace K) (κ : ℝ)
      (L : ScaledModel v κ) [WindowLaws L] [Bose] (I : Sector) (X : L.ι → Type)
      [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] (A : ∀ j, Env (X j)),
   
    ∀ θ H : ℝ, (N:ℝ)*S + F ≤ θ → θ ≤ C*S → S^2 - C*S ≤ H →
    ∀ δ : Fin (N+1) → D → ℝ, (∀ k i, |δ k i| ≤ α) →
    ∀ h : Fin N → D → ℝ, (∀ k i, |h k i - clock967 θ S k.castSucc| ≤ α) →
    let a := bed967 (N:=N) θ S F
    let T := drop967 (N:=N) θ S H
    ∀ (J : Type) [Fintype J] (base : Read L.series A)
      (f : Fin N → D → ∀ j, X j → L.R j)
      (n : Fin (N+1) → D → ∀ j, X j → L.R j)
      (y : Fin N → D → J → ∀ j, X j → L.R j)
      (e : Fin N → D → J → L.I → L.B),
    (∀ k i, ∀ᶠ j in L.U, (A j).Typed (Cut.full I).I (f k i j)) →
    (∀ k i, ∀ᶠ j in L.U, (A j).Typed (Cut.full I).I (n k i j)) →
    (∀ k i s, ∀ᶠ j in L.U, (A j).Typed (Cut.full I).I (y k i s j)) →
    (∀ k i, ∀ᶠ m in L.u, ∀ s, (L.lab m).av (e k i s m) ≤ exp (-(c*S/L.b m))) →
    (∀ (k : Fin N) i, Read.tap (up (clock967 θ S k.castSucc - α)) (f k i) ≤ base) →
    (∀ k i, Read.tap (up (height961 h a k i)) (n k i) ≤ base) →
    (∀ (k : Fin N) i s, Read.tap (up (clock967 θ S k.castSucc - α)) (y k i s) ≤ base) →
    (∀ k, demand944 (Cut.full I) A (f k)
      (fun i => rise 0 (h k i) (Set.Ico (l k.castSucc i) (l k.succ i))) ≤ base) →
    ∀ M : Fin N → L.I → Matrix D D L.B,
    (∀ k, ∀ᶠ m in L.u, ∀ t i, (L.lab m).av (M k m t i) ≤
      exp (-(safe936 ((coeff962 l δ T) k.succ) R t i/L.b m))) →
    let x := fun k : Fin N => input976 (f k) (n k.castSucc) (e k) (y k)
    let z := chain975 x (n (Fin.last N)) M
    (base ⊔ demand944 (Cut.full I) A (z 0)
      (fun i r => max 0 (H - coeff962 l δ T 0 i/r))).UB base
      (Asymptotic.const L.U (I.mass * (Fintype.card D *
        ((2:ℝ) * ((N+1:ℕ):ℝ) * (4*(4*B)^2/S)) - ∑ k, ∑ i, δ k i/l k i)) +
      ∑ i, toll L I (baseline952 H (fun k => height961 h a k i) (fun k => T k*l k i))) := by
  intro F B
  obtain ⟨hf,hb,hB,hR,hα⟩ := margins977 ha hr h₀ (Fintype.card D)
  have hbr : F ≤ B := (le_add_of_nonneg_right ha).trans hb
  have hl' (k i) : r₀ ≤ l k i := (show r₀ ≤ 2*r₀ by linarith only [h₀]).trans (hl k i)
  filter_upwards [uniformQuery1001 l R r₀ F B C hi hr h₀ hf hbr hB hR horder hl,
    uniformInputs1001 l R r₀ α c hr h₀ ha hc hl'] with
    S hprice hsup K iK iN v κ L iW iB I X iF iX A θ H ht hθ hH δ hd h hh a T J inst base f n y e hf' hn hy he
      hft hnt hyt hw M hm x z
  obtain ⟨htail,hlive⟩ := hsup K v κ L I X A θ ht h hh J base f n y e hf' hn hy he hft hnt hyt hw
  have hx : ∀ k i, ∀ᶠ j in L.U, (A j).Typed (Cut.full I).I (x k i j) :=
    fun k => typed976 (Cut.full I) A (f k) (n k.castSucc) (e k) (y k) (hf' k) (hn _) (hy k)
  have htop (k : Fin N) (i : D) : h k i ≤ clock967 θ S k.castSucc + (B-F) := by
    change F + α ≤ B at hb
    linarith only [hb,(abs_le.mp (hh k i)).2]
  refine hprice K v κ L I X A θ H ht hθ hH δ (fun k i => (hd k i).trans hα) h htop base z x M
    (typed975 (Cut.full I) A x (n (Fin.last N)) M hx (hn _)) hx hm
    (fun k => .of_forall fun j t s => recurse975 x (n (Fin.last N)) M k j t s)
    ?_ (fun k => hlive k _)
  dsimp only [z]
  rw [terminal975]
  exact htail

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.uniformQuery1001
#print axioms Erdos366.Skeleton.Neutral.uniformInputs1001
#print axioms Erdos366.Skeleton.Neutral.uniformMixed1001
