import OddValuation17.Certificate116

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk936 : Certificate := (E (P (P (P (P (S (State.search 155 192 41 4) chunk930) D) (E (P (S (State.search 5735 7296 41 3) chunk932) D) (E (P (P (S (State.search 212195 270144 43 3) chunk933) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 97 D) D)) D) (E (J 105 D) D)) D) D) (E (J 117 D) D)) (E (J 123 D) D)) D) (E (J 137 D) D)) D) D) (E (J 169 D) D)) (E (J 187 D) D)) D) D) (E (J 289 D) D)) D) D) (E (J 925 D) D)) D)) D)) D) D))) D) D) (E (P (P (P (P (S (State.search 4805 5958 41 4) chunk934) D) (E (P (P (S (State.search 177785 226404 43 3) chunk935) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 107 D) D)) D) D) (E (J 121 D) D)) (E (J 127 D) D)) D) (E (J 141 D) D)) D) D) (E (J 179 D) D)) (E (J 199 D) D)) D) D) (E (J 317 D) D)) D) D) (E (J 1273 D) D))) D)) D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk936 : (State.power 5 6 31 1 4).Closed :=
  checkCertificate_sound cert_chunk936 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk937 : Certificate := (P (P (P (P (P (P (P D (E (P D (E (J 65 D) (E (J 65 D) D))) (E (P (P D D) (E (J 65 D) D)) D))) D) D) (E (P (P (P (P (P (P D D) D) (E (J 73 D) (E (J 75 D) D))) (E (J 77 D) (E (J 79 D) D))) D) D) (E (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 75 D) D)) (E (J 79 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 79 D) (E (J 81 D) D))) D) D) (E (J 89 D) (E (J 91 D) D))) (E (J 93 D) (E (J 97 D) D))) D) D) (E (J 115 D) (E (J 119 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 81 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) D) (E (J 121 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk937 : (State.search 6235 7920 47 3).Closed :=
  checkCertificate_sound cert_chunk937 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk938 : Certificate := (P (P (P (P (P (P D (E (P D D) (E (P D D) D))) D) D) (E (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 65 D) (E (J 65 D) D))) (E (J 67 D) (E (J 67 D) D))) D) D) (E (P (P (P (P (P D D) (E (J 65 D) D)) (E (J 69 D) D)) D) D) D))) D) D) (E (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 69 D) D)) D) D) D)) D) D) D))) D) (E (P (S (State.search 6235 7920 47 3) chunk937) D) (E (P (P (P (P (P (P (P (P (P D (E D D)) (E (P (P D D) (E (J 67 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 79 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 93 D) D)) (E (J 99 D) D)) D) D) (E (J 121 D) D)) D) D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk938 : (State.search 145 180 43 4).Closed :=
  checkCertificate_sound cert_chunk938 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk939 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) (E (P D D) D))) (E (P (P D D) (E (J 69 D) (E (J 71 D) D))) (E (P (P (P D D) D) (E (J 71 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 71 D) (E (J 73 D) D))) D) D) (E (J 81 D) (E (J 81 D) D))) (E (J 83 D) (E (J 85 D) D))) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 81 D) (E (J 81 D) D))) D) (E (J 87 D) (E (J 89 D) D))) D) D) (E (J 99 D) (E (J 101 D) D))) (E (J 105 D) (E (J 107 D) D))) D) D) (E (J 131 D) (E (J 137 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 (P D D)) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 139 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk939 : (State.search 5945 7560 47 3).Closed :=
  checkCertificate_sound cert_chunk939 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk940 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 73 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) (E (J 105 D) D)) (E (J 111 D) D)) D) D) (E (J 141 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) (E (J 111 D) D)) D) D) (E (J 133 D) D)) (E (J 143 D) D)) D) D) (E (J 195 D) D)) D) D) (E (J 365 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk940 : (State.search 243745 310140 43 3).Closed :=
  checkCertificate_sound cert_chunk940 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk941 : Certificate := (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 73 D) (E (J 73 D) D))) D) D) (E (P (P (P (P D D) (E (J 73 D) D)) D) D) D))) (E (P (P (P (P (P D D) (E (J 75 D) (E (J 77 D) D))) D) D) (E (J 85 D) (E (J 87 D) D))) (E (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 77 D) D)) D) D) (E (J 87 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 83 D) (E (J 83 D) D))) D) (E (J 89 D) (E (J 89 D) D))) D) D) (E (J 101 D) (E (J 103 D) D))) (E (J 107 D) (E (J 111 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) (E (J 105 D) D)) (E (J 111 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk941 : (State.search 5365 6840 53 3).Closed :=
  checkCertificate_sound cert_chunk941 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk942 : Certificate := (P (P (P (P (P (S (State.search 5365 6840 53 3) chunk941) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 99 D) (E (J 101 D) D))) (E (J 103 D) (E (J 105 D) D))) D) (E (J 111 D) (E (J 115 D) D))) D) D) (E (J 133 D) (E (J 139 D) D))) (E (J 143 D) (E (J 149 D) D))) D) D) (E (J 197 D) (E (J 213 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 107 D) D)) D) (E (J 117 D) D)) D) D) (E (J 141 D) D)) (E (J 153 D) D)) D) D) (E (J 217 D) D)) D) D) D))) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 107 D) D)) D) D) (E (J 121 D) (E (J 125 D) D))) (E (J 127 D) (E (J 131 D) D))) D) (E (J 143 D) (E (J 147 D) D))) D) D) (E (J 179 D) (E (J 189 D) D))) (E (J 199 D) (E (J 211 D) D))) D) D) (E (J 321 D) (E (J 361 D) D))) D) D) (E (J 1337 D) (E (J 3283 D) D)))) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) (E (J 107 D) D)) D) (E (J 115 D) D)) D) D) (E (J 129 D) D)) (E (J 137 D) D)) D) (E (J 155 D) D)) D) D) (E (J 199 D) D)) (E (J 223 D) D)) D) D) (E (J 387 D) D)) D) D) (E (J 4557 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk942 : (State.search 5365 6840 43 3).Closed :=
  checkCertificate_sound cert_chunk942 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk943 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E D D)) D) (E (J 77 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) (E (J 91 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 87 D) D)) D) (E (J 95 D) D)) D) D) (E (J 109 D) D)) (E (J 117 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) (E (J 105 D) D)) (E (J 111 D) D)) D) (E (J 121 D) D)) D) D) (E (J 147 D) D)) (E (J 161 D) D)) D) D) (E (J 231 D) D)) D) D) D)) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 109 D) D)) D) (E (J 117 D) D)) D) D) (E (J 133 D) D)) (E (J 141 D) D)) D) (E (J 159 D) D)) D) D) (E (J 207 D) D)) (E (J 233 D) D)) D) D) (E (J 417 D) D)) D) D) (E (J 27165 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk943 : (State.search 198505 253260 43 3).Closed :=
  checkCertificate_sound cert_chunk943 _ (by decide +kernel)

end OddValuation17
