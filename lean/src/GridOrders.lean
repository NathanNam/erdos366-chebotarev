import OrthoFinal

/-! The constructed profiles depend only on the label and the
discrete data of the frequency. A quiet sample has no active
input or residual scalar output at any positive cutoff. -/

namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Net
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
variable {z z' : Z}

theorem extend_same (x y c d : K) (A : Net K Z n) (v : State Z n)
    (es : List (Event (Aut K))) (hp : p z = p z') (hl : cl z = cl z')
    (hv : v z = v z') (hi : A.src z = A.src z') (ho : A.dst z = A.dst z') :
    let B := extend p cl x y c d A v es
    B.src z = B.src z' ∧ B.dst z = B.dst z' := by
  induction es generalizing A v with
  | nil => exact ⟨hi,ho⟩
  | cons e es ih =>
    have he (i : Fin (n+1)) : e.offer p cl n z i = e.offer p cl n z' i := by
      simp only [Event.offer,Event.output,Event.exterior,hp,hl]
    have hu : e.auxIn p cl n z = e.auxIn p cl n z' := funext (fun i => he i.val)
    have hd : e.auxOut p cl v z = e.auxOut p cl v z' := by
      funext i
      simp only [Event.auxOut,hv,hu]
    rw [extend]
    apply ih
    · funext i
      simp only [Event.advance,hv,he]
    · simp only [Net.add,hi,hu]
    · simp only [Net.add,ho,hd]

theorem extend_quiet (x y c d : K) (A : Net K Z n) (v : State Z n)
    (es : List (Event (Aut K))) (hp : p z = quiet) (hv : v z = 0)
    (hi : A.src z = 0) (ho : A.dst z = 0) :
    let B := extend p cl x y c d A v es
    B.src z = 0 ∧ B.dst z = 0 := by
  induction es generalizing A v with
  | nil => exact ⟨hi,ho⟩
  | cons e es ih =>
    have he (i : Fin (n+1)) : e.offer p cl n z i = 0 := by
      simp [Event.offer,Event.output,Event.exterior,hp,Spec.clip,Spec.bottom,Spec.ceiling,
        Spec.base,quiet]
    have hu : e.auxIn p cl n z = 0 := funext (fun i => he i.val)
    have hd : e.auxOut p cl v z = 0 := by
      funext i
      simp [Event.auxOut,hv,hu]
    rw [extend]
    apply ih
    · funext i
      simp [Event.advance,hv,he]
    · apply funext; rintro (s|s)
      · exact congrFun hi s
      · exact congrFun hu s
    · apply funext; rintro (s|s)
      · exact congrFun ho s
      · exact congrFun hd s

theorem matrix_same (x y c d : K) (n : ℕ) (es : List (Event (Aut K)))
    (hp : p z = p z') (hl : cl z = cl z') :
    let A := matrix n p cl x y c d es
    A.incoming p z = A.incoming p z' ∧ A.dst z = A.dst z' := by
  have hs : start p n z = start p n z' := by funext i; simp only [Interlace.start,hp]
  obtain ⟨hi,ho⟩ := extend_same x y c d (beginNet K Z n) (start p n) es hp hl hs rfl rfl
  exact ⟨congrArg₂ Sum.elim hs hi,ho⟩

theorem matrix_quiet (x y c d : K) (n : ℕ) (cl : Z → Aut K) (es : List (Event (Aut K)))
    (hp : p z = quiet) :
    let A := matrix n p cl x y c d es
    A.incoming p z = 0 ∧ A.dst z = 0 := by
  have hs : start p n z = 0 := by funext i; simp [Interlace.start,hp,Spec.base,quiet]
  obtain ⟨hi,ho⟩ := extend_quiet (cl:=cl) x y c d (beginNet K Z n) (start p n) es hp hs rfl rfl
  refine ⟨?_,ho⟩
  apply funext; rintro (i|i)
  · exact congrFun hs i
  · exact congrFun hi i

theorem grid_orders_same (x y c d : K) (n J : ℕ) (d₀ : Listing (Aut K))
    {z z' : Samples K} (hp : allPieces z = allPieces z') (hl : label z = label z') :
    let A := construct x y c d n J d₀
    A.incoming allPieces z = A.incoming allPieces z' ∧ A.dst z = A.dst z' :=
  matrix_same x y c d n (schedule d₀ n J J) hp hl

theorem grid_quiet (x y c d : K) (n J : ℕ) (d₀ : Listing (Aut K))
    {z : Samples K} (hp : allPieces z = quiet) :
    let A := construct x y c d n J d₀
    A.incoming allPieces z = 0 ∧ A.dst z = 0 :=
  matrix_quiet x y c d n label (schedule d₀ n J J) hp

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms matrix_same
#print axioms matrix_quiet
#print axioms grid_orders_same
#print axioms grid_quiet
