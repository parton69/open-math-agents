import OddValuation17.Certificate118

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk952 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 75 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 89 D) D)) D) (E (J 97 D) D)) D) D) (E (J 111 D) D)) (E (J 119 D) D)) D) D) (E (J 155 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 107 D) D)) D) (E (J 119 D) D)) D) D) (E (J 143 D) D)) (E (J 155 D) D)) D) D) (E (J 221 D) D)) D) D) (E (J 461 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk952 : (State.search 172405 219492 43 3).Closed :=
  checkCertificate_sound cert_chunk952 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk953 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) (E (J 115 D) D)) (E (J 123 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 111 D) D)) (E (J 115 D) D)) D) (E (J 129 D) D)) D) D) (E (J 157 D) D)) (E (J 173 D) D)) D) D) (E (J 257 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk953 : (State.search 155585 198588 47 3).Closed :=
  checkCertificate_sound cert_chunk953 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk954 : Certificate := (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (P D (E D D)) D)) D) D) (E (P (P (P (P (P D D) (E (J 69 D) D)) (E (J 73 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 69 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 71 D) D)) D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) (E (J 99 D) D)) (E (J 105 D) D)) D) D) (E (J 131 D) D)) D) D) D)) D) D)) (E (S (State.search 172405 219492 43 3) chunk952) D)) D) (E (P (P (P (P (S (State.search 155585 198588 47 3) chunk953) D) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) (E (J 149 D) D)) D) (E (J 171 D) D)) D) D) (E (J 227 D) D)) (E (J 259 D) D)) D) D) (E (J 509 D) D)) D) D)) D)) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 107 D) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 131 D) D)) D) (E (J 143 D) D)) D) D) (E (J 167 D) D)) (E (J 179 D) D)) D) (E (J 211 D) D)) D) D) (E (J 305 D) D)) (E (J 365 D) D)) D) D) (E (J 1173 D) D)) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk954 : (State.search 4205 5226 37 4).Closed :=
  checkCertificate_sound cert_chunk954 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk955 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 81 D) D)) D) D) D)) (E (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 99 D) D)) (E (J 101 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 97 D) D)) D) (E (J 103 D) D)) D) D) (E (J 115 D) D)) (E (J 119 D) D)) D) (E (J 133 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 (P D D)) D)) D) D) (E (J 101 D) D)) D) (E (J 109 D) D)) D) D) (E (J 123 D) D)) (E (J 129 D) D)) D) (E (J 143 D) D)) D) D) (E (J 181 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk955 : (State.search 130355 167232 59 3).Closed :=
  checkCertificate_sound cert_chunk955 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk956 : Certificate := (P (P (P (P (P (P (P (P (S (State.search 130355 167232 59 3) chunk955) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) (E (J 115 D) D)) D) D) (E (J 127 D) D)) D) (E (J 137 D) D)) D) D) (E (J 159 D) D)) (E (J 169 D) D)) D) (E (J 197 D) D)) D) D) (E (J 277 D) D)) (E (J 327 D) D)) D) D) D)) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 127 D) D)) (E (J 131 D) D)) D) (E (J 137 D) D)) D) D) D) (E (J 157 D) D)) D) D) (E (J 181 D) D)) D) (E (J 203 D) D)) D) D) (E (J 255 D) D)) (E (J 283 D) D)) D) (E (J 371 D) D)) D) D) (E (J 801 D) D)) (E (J 1427 D) D)) D)) D)) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 155 D) D)) (E (J 159 D) D)) D) (E (J 169 D) D)) (E (J 175 D) D)) D) (E (J 187 D) D)) D) D) D) (E (J 227 D) D)) D) D) (E (J 277 D) D)) D) (E (J 333 D) D)) D) D) (E (J 509 D) D)) (E (J 631 D) D)) D) (E (J 1321 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk956 : (State.search 130355 167232 43 3).Closed :=
  checkCertificate_sound cert_chunk956 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk957 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) (E (P D D) D))) (E (P (P D D) (E (P (P (P D D) (E (P (P (P D (E D (E (J 55 D) D))) D) D) (E (P (P (P D (E (J 55 D) D)) D) D) D))) D) (E (P (P (P D D) (E (P (P (P D (E (J 55 D) D)) D) D) D)) D) D))) (E (P (P (P D (E D D)) D) (E (P (P (P D D) (E (P (P (P D (E (J 55 D) D)) D) D) D)) D) D)) D))) D) (S (State.power 5 6 37 1 4) chunk927)) D) D) (S (State.power 5 6 31 1 4) chunk936)) (E (S (State.search 145 180 31 4) chunk951) (E (P (P (P (S (State.search 4205 5226 37 4) chunk954) D) D) (E (P (P (P (P (P (S (State.search 130355 167232 43 3) chunk956) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 187 D) D)) (E (J 193 D) D)) D) (E (J 207 D) D)) (E (J 217 D) D)) D) (E (J 237 D) D)) D) D) D) (E (J 303 D) D)) D) D) (E (J 401 D) D)) D) (E (J 529 D) D)) D) D) (E (J 1165 D) D)) (E (J 2093 D) D)) D)) D)) D) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 323 D) D)) D) (E (J 361 D) D)) (E (J 385 D) D)) D) (E (J 447 D) D)) (E (J 489 D) D)) D) (E (J 611 D) D)) D) D) D) (E (J 1389 D) D)) D) D)) D)) D) D) (E (P D D) D))) (E (P D (E (P (P D D) D) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk957 : (State.search 5 6 29 5).Closed :=
  checkCertificate_sound cert_chunk957 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk958 : Certificate := (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P D D) D) (E (P (P D D) D) D))) (E (P (P D D) (E (P (P D D) D) D)) D))) D) D) (E (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E D D)) D) (E (J 77 D) D)) D) D) (E (P (P (P D (E (J 77 D) D)) D) D) D))) (E (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) (E (J 81 D) D))) D) D) (E (J 91 D) (E (J 93 D) D))) (E (P (P (P (P (P D D) (E (J 81 D) D)) D) D) (E (J 93 D) D)) D))) D) D) (E (P (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 79 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 77 D) D)) D) (E (J 81 D) D)) D) D) (E (J 93 D) D)) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk958 : (State.search 115 144 53 4).Closed :=
  checkCertificate_sound cert_chunk958 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk959 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) (E (J 93 D) (E (J 95 D) D))) D) D) (E (P (P (P (P (P D (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) (E (J 99 D) (E (J 101 D) D))) D) D) (E (J 115 D) (E (J 119 D) D))) (E (P (P (P (P (P (P (P D (E (J 89 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 119 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) (E (J 105 D) D)) (E (J 109 D) (E (J 113 D) D))) D) (E (J 121 D) (E (J 125 D) D))) D) D) (E (J 147 D) (E (J 153 D) D))) (E (J 159 D) (E (J 167 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) (E (J 127 D) D)) D) D) (E (J 155 D) D)) (E (J 169 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk959 : (State.search 5405 6912 53 3).Closed :=
  checkCertificate_sound cert_chunk959 _ (by decide +kernel)

end OddValuation17
