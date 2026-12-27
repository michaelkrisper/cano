CFLAGS ?= -O3 -Wall -Wextra
PREFIX ?= $(HOME)/.local
VERSION := $(shell git describe --tags --match 'v*' 2>/dev/null || echo dev)
DEFS := -DVERSION='"$(VERSION)"'

all: cano

cano: cano.c
	$(CC) $(CFLAGS) $(DEFS) -s -o $@ $< $(LDFLAGS)

test_model: tests/model.c cano.c
	$(CC) $(CFLAGS) -Wno-unused-function -g -fsanitize=address,undefined -fno-sanitize-recover=all -o $@ $<

cano-asan: cano.c
	$(CC) $(CFLAGS) -g -fsanitize=address,undefined -fno-sanitize-recover=all -o $@ $<

# one binary without any library, as attached to the releases
static:
	$(MAKE) -B cano CC=musl-gcc LDFLAGS=-static

lint:
	$(CC) -O2 -Wall -Wextra -Werror -c -o /dev/null cano.c

test: cano cano-asan test_model
	./test_model
	python3 tests/e2e.py ./cano
	python3 tests/e2e.py ./cano-asan

install: cano
	install -Dm755 cano $(PREFIX)/bin/cano

clean:
	rm -f cano cano-asan test_model

.PHONY: all static lint test install clean
