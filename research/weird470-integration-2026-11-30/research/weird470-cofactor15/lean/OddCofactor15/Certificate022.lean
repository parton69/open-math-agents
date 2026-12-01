import OddCofactor15.Certificate021
namespace OddCofactor15
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk176 : Certificate := (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P D D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 75 D) D)) (E (J 77 D) D)) D) D) (E (J 91 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D D) (E (J 69 D) D)) (E (J 71 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D) (E (J 101 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 85 D) D)) D) D) (E (J 97 D) D)) (E (J 103 D) D)) D) D) (E (J 127 D) D)) D) D) (E (J 183 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk176 : (State.search 155 192 41 4).Closed :=
  checkCertificate_sound cert_chunk176 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk177 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 71 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 139 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) (E (J 97 D) D)) (E (J 99 D) D)) D) (E (J 109 D) D)) D) D) (E (J 129 D) D)) (E (J 139 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 345 D) D)) D) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) (E (J 125 D) D)) D) D) (E (J 151 D) D)) (E (J 165 D) D)) D) D) (E (J 241 D) D)) D) D) (E (J 557 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk177 : (State.search 5735 7296 41 3).Closed :=
  checkCertificate_sound cert_chunk177 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk178 : Certificate := (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 65 D) D)) (E (J 67 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E (P D (E (J 65 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 77 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D) (E (J 115 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 69 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 71 D) D)) D) D) (E (J 81 D) D)) (E (J 83 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) (E (J 99 D) D)) (E (J 105 D) D)) D) D) (E (J 131 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 95 D) D)) D) (E (J 105 D) D)) D) D) (E (J 123 D) D)) (E (J 131 D) D)) D) D) (E (J 175 D) D)) D) D) (E (J 301 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk178 : (State.search 145 180 41 4).Closed :=
  checkCertificate_sound cert_chunk178 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk179 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 73 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 101 D) D)) (E (J 107 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) (E (J 111 D) D)) D) D) (E (J 133 D) D)) (E (J 143 D) D)) D) D) (E (J 197 D) D)) D) D) D)) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) (E (J 107 D) D)) D) D) (E (J 121 D) D)) (E (J 127 D) D)) D) (E (J 143 D) D)) D) D) (E (J 179 D) D)) (E (J 199 D) D)) D) D) (E (J 321 D) D)) D) D) (E (J 1337 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk179 : (State.search 5365 6840 43 3).Closed :=
  checkCertificate_sound cert_chunk179 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk180 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 83 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) (E (J 91 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 115 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 107 D) D)) (E (J 111 D) D)) D) (E (J 123 D) D)) D) D) (E (J 151 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) (E (J 135 D) D)) (E (J 141 D) D)) D) (E (J 161 D) D)) D) D) (E (J 209 D) D)) (E (J 237 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk180 : (State.search 4495 5760 53 3).Closed :=
  checkCertificate_sound cert_chunk180 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk181 : Certificate := (P (P (P (P (P (P (S (State.search 4495 5760 53 3) chunk180) D) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 133 D) D)) D) D) (E (J 149 D) D)) D) (E (J 165 D) D)) D) D) (E (J 197 D) D)) (E (J 213 D) D)) D) (E (J 259 D) D)) D) D) (E (J 417 D) D)) (E (J 541 D) D)) D) D)) D)) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 179 D) D)) D) D) (E (J 211 D) D)) D) (E (J 241 D) D)) D) D) (E (J 321 D) D)) (E (J 365 D) D)) D) (E (J 525 D) D)) D) D) (E (J 2173 D) D))) D)) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 225 D) D)) D) D) (E (J 275 D) D)) D) (E (J 329 D) D)) D) D) (E (J 497 D) D)) (E (J 615 D) D)) D) (E (J 1253 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk181 : (State.search 4495 5760 41 3).Closed :=
  checkCertificate_sound cert_chunk181 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk182 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D) D)) D)) D) (E (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E D D)) D) D) (E (J 67 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (J 65 D) D)) (E (J 67 D) D)) D) D) (E (J 77 D) D)) D) D) (E (J 95 D) D)) D) D)) D)) D) D)) D) D) (E (P (P (P (P (S (State.search 155 192 41 4) chunk176) D) (E (P (S (State.search 5735 7296 41 3) chunk177) D) D)) D) D) D)) (E (P (P (P (P (P (S (State.search 145 180 41 4) chunk178) D) (E (P (P (S (State.search 5365 6840 43 3) chunk179) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) (E (J 149 D) D)) D) (E (J 169 D) D)) D) D) (E (J 225 D) D)) (E (J 257 D) D)) D) D) (E (J 499 D) D)) D) D)) D)) D) D)) D) D) (E (P (P (P (P (S (State.search 4495 5760 41 3) chunk181) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P D (E (J 359 D) D)) D) D) D) (E (J 535 D) D)) D) D) (E (J 937 D) D)) D) (E (J 2157 D) D)) D)) D)) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk182 : (State.search 5 6 29 5).Closed :=
  checkCertificate_sound cert_chunk182 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk183 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P D D) D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E D D)) D) (E (J 77 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) (E (J 91 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) (E (J 115 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 105 D) D)) (E (J 109 D) D)) D) (E (J 121 D) D)) D) D) (E (J 147 D) D)) (E (J 159 D) D)) D) D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk183 : (State.search 115 144 47 4).Closed :=
  checkCertificate_sound cert_chunk183 _ (by decide +kernel)

end OddCofactor15
