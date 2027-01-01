import SK1047End
import SK1048End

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
set_option maxHeartbeats 1050000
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

theorem scaleLimits1049 [WindowLaws L] (hl : ∀ k i, 0 < l k i)
    {U : Type} [Fintype U] (P : Finset Nat.Primes) (levels : U → ℝ) (r : D → ℝ → ℝ)
    (s : ℝ) (hp : (Γ.shift (fun _ => up s)).Assigns (fun _ => Env.atom I X) p)
    (hs : ProbeCalculus.Internal.Ctx.Slices (L:=fun m => (L.lab m).series) (u:=L.u) Γ Δ)
    (q : ∀ j, Body (L.series.lab j) (T j × (U → alphabet998 L P j))) (E : ℝ)
    (hb : (rawBill1009 L.series I (alphabet998 L P) levels Γ.b q Γ.A - Γ.price) -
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
    Tendsto (fun m => max (real1046 R (sen m) - B m - real1046 R (win m) - E) 0)
      L.u (𝓝 0) := by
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
  refine limits1046 sen win B E ?_ ?_ ?_ ?_
  · refine .of_forall fun m => ⟨I.mass * log (Nat.card (letters996 P (L.b m))) * ∑ k, levels k, ?_⟩
    rw [← Asymptotic.mk_const]
    exact Asymptotic.mk_mono ((Δ m).sep.mono fun z hz =>
      floor1045 I levels ((Δ m).A z) hz (q (m,z)))
  · intro m
    unfold win
    rw [windowPrice1037]
    exact ProbeCalculus.Internal.Ctx.eval_nonneg ((Δ m).shift (fun _ => up s))
      (layers1042 I A σ proj l h f m) (fun z => p (m,z))
  · rw [he]
    exact ceiling1044 I σ proj l h f hl hp
  · rw [hf,he,baselinePrice1038]
    exact hb

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scaleLimits1049
