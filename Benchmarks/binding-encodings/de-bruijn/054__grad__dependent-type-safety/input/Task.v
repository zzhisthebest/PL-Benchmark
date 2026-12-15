Require Export beta.

Theorem preservation : forall D G a A,
  Typing D G a A -> forall a', Step (length D) a a' -> Typing D G a' A.

Theorem progress : forall a A,
  Typing nil nil a A -> value a \/ exists a', Step 0 a a'.
