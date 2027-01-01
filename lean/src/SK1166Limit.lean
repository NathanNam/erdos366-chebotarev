import SK1049End
import SK1033End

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
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} 
    {κ : ℝ} {L : ScaledModel v κ} (I : Sector)
    {X : Type} [Finite X] [Nonempty X] {N : ℕ}
set_option maxHeartbeats 16000000
set_option maxRecDepth 62000


variable {F : Type} [Field F]
    (σ : F →+* L.B) {Z : Type} (proj : ∀ _ : L.ι, X → Z)

variable {D : Type} [Fintype D]
    (l : Fin (N+1) → D → ℝ)
    (h : Fin N → D → ℝ) (f : Fin N → D → Z → F)

variable {T : L.ι → Type} [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
    {Γ : ProbeCalculus.Internal.Ctx L.series T}
    {Δ : ∀ m, ProbeCalculus.Internal.Ctx (L.lab m).series (fun j => T (m,j))}
    {p : ∀ j, T j → X}

/-- Spectral 3686–3696. Transfer both inequalities to the iterated limit. -/
theorem absolute1166 [WindowLaws L] (hl : ∀ k i, 0 < l k i)
    {U : Type} [Fintype U] (P : Finset Nat.Primes) (levels : U → ℝ) (r : D → ℝ → ℝ)
    (s : ℝ) (hp : (Γ.shift (fun _ => up s)).Assigns (fun _ => Env.atom I X) p)
    (hs : ProbeCalculus.Internal.Ctx.Slices (L:=fun m => (L.lab m).series) (u:=L.u) Γ Δ)
    (q : ∀ j, Body (L.series.lab j) (T j × (U → alphabet998 L P j))) (E : ℝ)
    (hd : Asymptotic.const L.U (-E) ≤ (rawBill1009 L.series I (alphabet998 L P) levels Γ.b q Γ.A - Γ.price) -
        (Asymptotic.mk L.U (fun j => I.mass * (∑ a : P, log (size995 a.val (L.b j.1))) *
          ∑ k, levels k) + ∑ i, toll L I (r i)) -
        (Γ.shift (fun _ => up s)).eval (windows1019 I (fun _ => Env.atom I X) σ proj ⊥ l h f) p)
    (hu : (rawBill1009 L.series I (alphabet998 L P) levels Γ.b q Γ.A - Γ.price) -
        (Asymptotic.mk L.U (fun j => I.mass * (∑ a : P, log (size995 a.val (L.b j.1))) *
          ∑ k, levels k) + ∑ i, toll L I (r i)) -
        (Γ.shift (fun _ => up s)).eval (windows1019 I (fun _ => Env.atom I X) σ proj ⊥ l h f) p ≤
        Asymptotic.const L.U E) :
    let A := fun _ : L.ι => Env.atom I X
    let sen := fun m => sensor1037 I (fun z => alphabet998 L P (m,z)) levels (Δ m) (fun z => q (m,z))
    let win := fun m => window1037 ((Δ m).shift (fun _ => up s))
      (layers1042 I A σ proj l h f m) (fun z => p (m,z))
    let B := baseline1038 L I P levels r
    let R := LocalModel.U L.B
    (∀ᶠ m in L.u, Tendsto (sen m) R (𝓝 (real1046 R (sen m))) ∧
      Tendsto (win m) R (𝓝 (real1046 R (win m)))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in L.u,
      |real1046 R (sen m) - B m - real1046 R (win m)| ≤ E + ε := by
  intro A sen win B R
  have he : Asymptotic.mk L.U (fun j => win j.1 j.2) =
      (Γ.shift (fun _ => up s)).eval (windows1019 I A σ proj ⊥ l h f) p := by
    rw [layersPrice1043 I A σ proj l h f (fun _ _ => .of_forall fun _ => Env.typed_atom) s hp hs,
      ← Asymptotic.pack_mk L.u R win]
    exact congrArg (Asymptotic.pack L.u R) (funext fun m => windowPrice1037 _)
  have hf : Asymptotic.mk L.U (fun j => sen j.1 j.2) =
      rawBill1009 L.series I (alphabet998 L P) levels Γ.b q Γ.A - Γ.price := by
    rw [← sensorPrice1037]
    apply Asymptotic.mk_congr
    refine L.eventually_iff.mpr (hs.mono fun m hm => .of_forall fun z => ?_)
    simp only [sen,sensor1037,price1037,(hm z).1,(hm z).2]
  obtain ⟨ht,hu'⟩ := scaleLimits1049 I σ proj l h f hl P levels r s hp hs q E hu
  have hlo : Asymptotic.mk L.U (fun _ => -E) ≤
      Asymptotic.mk L.U (fun j => sen j.1 j.2 - baseline1038 L I P levels r j.1 -
        win j.1 j.2) := by
    rw [Asymptotic.mk_const,Asymptotic.mk_sub,Asymptotic.mk_sub,hf,he,baselinePrice1038]
    exact hd
  refine ⟨ht,fun ε heps => ?_⟩
  filter_upwards [ht,hu'.eventually (gt_mem_nhds heps),
      L.eventually_iff.mp (Asymptotic.mk_le.mp hlo ε heps)] with m hm hu₁ hd₁
  refine abs_le.mpr ⟨?_,sub_le_iff_le_add'.mp ((le_max_left _ _).trans hu₁.le)⟩
  have hlim : Tendsto (fun z => sen m z - B m - win m z + ε) R
      (𝓝 (real1046 R (sen m) - B m - real1046 R (win m) + ε)) :=
    (((hm.1.sub tendsto_const_nhds).sub hm.2).add tendsto_const_nhds)
  have hval : -E ≤ real1046 R (sen m) - B m - real1046 R (win m) + ε :=
    ge_of_tendsto hlim hd₁
  linarith only [hval]

/-- A single shifted estimate suffices for every deeper tapped floor. -/
theorem floorLimits1166 [WindowLaws L] (hl : ∀ k i, 0 < l k i)
    {U : Type} [Fintype U] (P : Finset Nat.Primes) (levels : U → ℝ) (r : D → ℝ → ℝ)
    (s : ℝ) (hx : Γ.Local (fun _ => Env.atom I X) p)
    (hp : Γ.At (fun _ => up (-s)) p)
    (hs : ProbeCalculus.Internal.Ctx.Slices (L:=fun m => (L.lab m).series) (u:=L.u) Γ Δ)
    (q : ∀ j, Body (L.series.lab j) (T j × (U → alphabet998 L P j))) (E : ℝ)
    (hd : Asymptotic.const L.U (-E) ≤ (rawBill1009 L.series I (alphabet998 L P) levels Γ.b q Γ.A - Γ.price) -
        (Asymptotic.mk L.U (fun j => I.mass * (∑ a : P, log (size995 a.val (L.b j.1))) *
          ∑ k, levels k) + ∑ i, toll L I (r i)) -
        windowValue1033 I (fun _ => Env.atom I X) σ proj l h f Γ p s)
    (hu : (rawBill1009 L.series I (alphabet998 L P) levels Γ.b q Γ.A - Γ.price) -
        (Asymptotic.mk L.U (fun j => I.mass * (∑ a : P, log (size995 a.val (L.b j.1))) *
          ∑ k, levels k) + ∑ i, toll L I (r i)) -
        windowValue1033 I (fun _ => Env.atom I X) σ proj l h f Γ p s ≤
        Asymptotic.const L.U E) :
    let A := fun _ : L.ι => Env.atom I X
    let sen := fun m => sensor1037 I (fun z => alphabet998 L P (m,z)) levels (Δ m) (fun z => q (m,z))
    ∀ᶠ a : ℝ in atBot,
    let win := fun m => window1037 ((Δ m).shift (fun _ => up (-a)))
      (layers1042 I A σ proj l (fun k i => h k i - a) f m) (fun z => p (m,z))
    let B := baseline1038 L I P levels r
    let R := LocalModel.U L.B
    (∀ᶠ m in L.u, Tendsto (sen m) R (𝓝 (real1046 R (sen m))) ∧
      Tendsto (win m) R (𝓝 (real1046 R (win m)))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in L.u,
      |real1046 R (sen m) - B m - real1046 R (win m)| ≤ E + ε := by
  intro A sen
  filter_upwards [eventually_le_atBot (-s)] with a ha
  have hp' : Γ.At (fun _ => up (- -a)) p := by
    rw [neg_neg]
    exact hp.cool (.of_forall fun _ _ => by simpa using ha)
  have he := floor1033 I A σ proj l h f Γ p hx
    (fun _ _ => .of_forall fun _ => Env.typed_atom) hl hp hp'
  rw [he] at hd hu
  unfold windowValue1033 at hd hu
  simp only [← sub_eq_add_neg] at hd hu
  exact absolute1166 I σ proj l (fun k i => h k i - a) f hl P levels r (-a)
    (assign1029 hx hp' (by simp)) hs q E hd hu


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.absolute1166
#print axioms Erdos366.Skeleton.Neutral.floorLimits1166
