build/plbench_axioms/check_axioms.cmxs: check_axioms.mlg META
	mkdir -p build/plbench_axioms
	cp $^ build/plbench_axioms/
	cd build/plbench_axioms && rocq preprocess-mlg check_axioms.mlg && ocamlfind ocamlopt -rectypes -shared -package rocq-runtime.vernac -o check_axioms.cmxs check_axioms.ml
