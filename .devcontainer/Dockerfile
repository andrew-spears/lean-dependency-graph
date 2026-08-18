# syntax=docker/dockerfile:1
FROM mcr.microsoft.com/devcontainers/typescript-node:1-20-bookworm

# Avoid prompts during package installation
ENV DEBIAN_FRONTEND=noninteractive
ENV OPAMYES=1
ENV OPAMCONFIRMLEVEL=unsafe-yes
ENV OPAM_ROOT=/opt/opam

# System dependencies
RUN apt-get update \
    && apt-get install -y --no-install-recommends \
        build-essential \
        git \
        curl \
        ca-certificates \
        opam \
        m4 \
        pkg-config \
        libgmp-dev \
    && rm -rf /var/lib/apt/lists/*

# ── Global npm tools (installed as root so they land in /usr/local) ──
RUN npm install -g --ignore-scripts \
        yo@5.0.0 \
        generator-code@1.11.4 \
        @vscode/vsce@3.2.2 \
        @vscode/test-cli@0.0.10

# Claude Code needs postinstall scripts to fetch its native binary
RUN npm install -g @anthropic-ai/claude-code

# ── Opam + Rocq/Coq setup ──
# Init opam into /opt/opam explicitly, then install Coq
RUN opam init --disable-sandboxing --bare --root=/opt/opam \
    && opam switch create --root=/opt/opam coq ocaml-base-compiler.4.14.2 \
    && opam install --root=/opt/opam coq-core coq.8.20.0 \
    && opam clean --root=/opt/opam -a -c -s --logs

# Base image user is 'node' (uid 1000). Grant it ownership of opam root.
RUN chown -R node:node /opt/opam

# Ensure opam env is loaded in every shell for the node user
RUN echo 'export OPAM_ROOT=/opt/opam' >> /home/node/.bashrc \
    && echo 'eval $(opam env --root=/opt/opam --switch=coq --set-root)' >> /home/node/.bashrc \
    && echo 'export OPAM_ROOT=/opt/opam' >> /home/node/.profile \
    && echo 'eval $(opam env --root=/opt/opam --switch=coq --set-root)' >> /home/node/.profile
