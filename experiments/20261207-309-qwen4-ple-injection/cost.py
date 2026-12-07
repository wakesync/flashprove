"""Operation counts, not constraints or timing."""
import json


def counts():
    h, streams, taps, dilation = 2048, 4, 4, 3
    c = h*streams
    linear = h*(c+h)
    state = c*(taps-1)*dilation
    q4a, q4c = 342360064, 1153515520
    assert (linear,state) == (20971520,73728)
    return dict(ple_layers=1,key_macs=h*c,value_macs=h*h,linear_macs=linear,
                rms_groups=3*streams,rms_width=h,gate_macs=c,signed_sqrt=streams,
                sigmoid=streams,broadcast_products=c,conv_macs=c*taps,silu=c,
                residual_adds=c,outer_adds_separately=c,state_scalars=state,
                state_bf16_bytes=2*state,state_q16_int32_bytes=4*state,prior_ids=2,
                q4a_linear_macs=q4a,q4c_linear_macs=q4c,combined_linear_macs=q4a+q4c+linear)


if __name__ == '__main__':
    print(json.dumps(counts(),indent=2,sort_keys=True))
