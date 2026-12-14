FROM mcr.microsoft.com/devcontainers/base:bookworm

ENV ELAN_HOME=/usr/local/elan
ENV PATH="/usr/local/elan/bin:${PATH}"

RUN apt-get update \
    && apt-get install -y --no-install-recommends build-essential ca-certificates curl python3 \
    && curl --proto '=https' --tlsv1.2 -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh \
    && sh /tmp/elan-init.sh -y --no-modify-path --default-toolchain none \
    && rm /tmp/elan-init.sh \
    && ln -s "${ELAN_HOME}/bin/"* /usr/local/bin/ \
    && chown -R vscode:vscode "${ELAN_HOME}" \
    && apt-get clean \
    && rm -rf /var/lib/apt/lists/*

COPY lean-toolchain /tmp/lean-toolchain
RUN toolchain="$(cat /tmp/lean-toolchain)" \
    && runuser -u vscode -- elan toolchain install "$toolchain" \
    && runuser -u vscode -- elan default "$toolchain" \
    && rm /tmp/lean-toolchain
