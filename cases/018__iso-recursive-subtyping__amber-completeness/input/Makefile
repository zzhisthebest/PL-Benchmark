# A dependency directory is named after its Rocq library (for example, Metalib).
LIBRARIES := $(wildcard .rocq-deps/*)
LIBRARY_FLAGS := $(foreach lib,$(LIBRARIES),-R $(lib) $(notdir $(lib)))

.PHONY: all clean
all: Makefile.coq
	$(MAKE) -f Makefile.coq

Makefile.coq: _CoqProject Makefile
	rocq makefile -f _CoqProject $(LIBRARY_FLAGS) -o Makefile.coq

clean:
	$(MAKE) -f Makefile.coq clean
