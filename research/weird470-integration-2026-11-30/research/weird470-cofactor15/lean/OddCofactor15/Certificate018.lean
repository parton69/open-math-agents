import OddCofactor15.Certificate017
namespace OddCofactor15
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk144 : Certificate := (P (P (S (State.search 2261 2880 33 3) chunk143) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 157 D) D)) D) (E (J 163 D) D)) D) D) D) D) D) D) (E (J 195 D) D)) D) (E (J 207 D) D)) (E (J 215 D) D)) D) (E (J 233 D) D)) (E (J 243 D) D)) D) (E (J 271 D) D)) D) D) D) (E (J 359 D) D)) D) D) (E (J 507 D) D)) D) (E (J 729 D) D)) D) D) (E (J 2901 D) D))) (E (J 75 D) D))) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 237 D) D)) D) (E (J 253 D) D)) D) D) D) D) D) D) (E (J 335 D) D)) D) (E (J 375 D) D)) (E (J 401 D) D)) D) (E (J 467 D) D)) (E (J 513 D) D)) D) (E (J 649 D) D)) D) D) D) (E (J 1601 D) D)) D) D)) (E (J 93 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk144 : (State.search 2261 2880 29 3).Closed :=
  checkCertificate_sound cert_chunk144 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk145 : Certificate := (E (P (P (P (P (P (S (State.search 119 144 29 4) chunk139) D) D) (S (State.power 119 144 23 1 3) chunk141)) D) (E (J 21 (P (P (P (S (State.search 2261 2880 29 3) chunk144) D) D) (E (J 317 D) (E (J 751 D) D)))) (E (J 21 (P (P (P (P (P (P (P (P (P (P D (E (J 51 D) D)) D) (E (J 59 D) D)) D) D) (E (J 87 D) D)) (E (J 107 D) D)) D) D) (E (J 1955 D) D))) D))) (E (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) D) D) D)) (E (P (P (P (P D (E (P D D) D)) D) D) (E (J 35 (P (P (P (P D (E (J 195 D) D)) (E (J 251 D) D)) D) (E (J 709 D) D))) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 39 (P (P D (E (J 661 D) D)) (E (J 2473 D) D))) D)) D) D) (E (J 49 D) D)) (E (J 57 D) D)) D) D) D)) D) (E (J 23 (P (P (P (P (P (P (P (P (P D (E (J 53 D) D)) D) (E (J 61 D) D)) D) D) (E (J 93 D) D)) (E (J 115 D) D)) D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk145 : (State.power 7 8 17 1 4).Closed :=
  checkCertificate_sound cert_chunk145 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk146 : Certificate := (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 57 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 61 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 69 D) D)) D) D) (E (J 83 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E D D)) (E (J 63 D) D)) D) D) (E (J 73 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 73 D) D)) D) D) (E (J 85 D) D)) D) D) (E (J 107 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 79 D) D)) D) D) (E (J 93 D) D)) D) D) (E (J 121 D) D)) D) (E (J 159 D) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk146 : (State.search 91 112 37 4).Closed :=
  checkCertificate_sound cert_chunk146 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk147 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) (E (J 65 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 75 D) D)) (E (J 77 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) D) (E (J 117 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 87 D) D)) D) (E (J 95 D) D)) D) D) (E (J 111 D) D)) (E (J 117 D) D)) D) D) (E (J 151 D) D)) D) D) (E (J 235 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) (E (J 107 D) D)) D) D) (E (J 125 D) D)) (E (J 135 D) D)) D) D) (E (J 181 D) D)) D) D) (E (J 317 D) D)) D) (E (J 827 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk147 : (State.search 2821 3584 41 3).Closed :=
  checkCertificate_sound cert_chunk147 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk148 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 75 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 89 D) D)) D) (E (J 97 D) D)) D) D) (E (J 113 D) D)) (E (J 121 D) D)) D) D) (E (J 155 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) (E (J 105 D) D)) (E (J 109 D) D)) D) (E (J 119 D) D)) D) D) (E (J 145 D) D)) (E (J 157 D) D)) D) D) (E (J 223 D) D)) D) D) (E (J 477 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk148 : (State.search 2639 3360 43 3).Closed :=
  checkCertificate_sound cert_chunk148 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk149 : Certificate := (P (P (P (P (S (State.search 2639 3360 43 3) chunk148) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 119 D) D)) (E (J 123 D) D)) D) (E (J 137 D) D)) D) D) (E (J 173 D) D)) (E (J 191 D) D)) D) D) (E (J 297 D) D)) D) D) (E (J 1009 D) D)) D)) D)) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 107 (P D (E D D))) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) (E (J 169 D) D)) (E (J 181 D) D)) D) (E (J 215 D) D)) D) D) (E (J 311 D) D)) (E (J 375 D) D)) D) D) (E (J 1281 D) D)) D)) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk149 : (State.search 2639 3360 35 3).Closed :=
  checkCertificate_sound cert_chunk149 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk150 : Certificate := (P (P (P (P (S (State.search 91 112 37 4) chunk146) D) D) (E (P (P (P (P (S (State.search 2821 3584 41 3) chunk147) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 103 D) D)) D) (E (J 111 D) D)) D) D) (E (J 125 D) D)) (E (J 131 D) D)) D) (E (J 147 D) D)) D) D) (E (J 185 D) D)) (E (J 207 D) D)) D) D) (E (J 341 D) D)) D) D) (E (J 1747 D) D))) D)) D) D) (E (P D D) D))) (E (P (P (S (State.search 2639 3360 35 3) chunk149) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 179 D) D)) D) (E (J 189 D) D)) (E (J 195 D) D)) D) (E (J 211 D) D)) (E (J 219 D) D)) D) (E (J 241 D) D)) D) D) D) (E (J 311 D) D)) D) D) (E (J 413 D) D)) D) (E (J 551 D) D)) D) D) (E (J 1271 D) D)) (E (J 2461 D) D)) D)) (E (J 73 D) D))) (E (P (P (P D D) D) (E (J 75 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk150 : (State.search 91 112 29 4).Closed :=
  checkCertificate_sound cert_chunk150 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk151 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E D D)) D) (E (J 87 (P D (E D D))) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) (E (J 107 D) D)) D) (E (J 115 D) D)) D) D) (E (J 131 D) D)) (E (J 137 D) D)) D) (E (J 155 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) (E (J 149 D) D)) D) (E (J 171 D) D)) D) D) (E (J 225 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk151 : (State.search 2093 2688 59 3).Closed :=
  checkCertificate_sound cert_chunk151 _ (by decide +kernel)

end OddCofactor15
