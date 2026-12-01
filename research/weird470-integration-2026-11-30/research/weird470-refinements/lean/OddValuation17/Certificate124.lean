import OddValuation17.Certificate123

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk992 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 96715 125424 69 3) chunk991) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 305 D) D)) (E (J 323 D) D)) D) (E (J 373 D) D)) D) D) D) (E (J 567 D) D)) D) D) (E (J 1041 D) D)) D) (E (J 2803 D) D)) D)) D)) D) D) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P D (E (J 457 D) D)) D) (E (J 547 D) D)) (E (J 611 D) D)) D) (E (J 811 D) D)) D) D) D) (E (J 3157 D) D)) D)) D)) (E (J 89 (P (P (P (P (P (P (P (P (P (P D (E (J 551 D) D)) (E (J 609 D) D)) D) (E (J 779 D) D)) (E (J 915 D) D)) D) (E (J 1455 D) D)) D) D) D)) D)) D) D) (E (J 109 (P (P D (E (J 4035 D) D)) D)) D)) D) D) (E (J 147 D) D)) D) (E (J 209 D) D)) (E (J 273 D) D)) D) (E (J 923 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk992 : (State.search 96715 125424 37 3).Closed :=
  checkCertificate_sound cert_chunk992 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk993 : Certificate := (P (P (P (P (S (State.search 115 144 37 4) chunk973) D) D) (E (P (P (P (P (P (P (P (S (State.search 3565 4608 47 3) chunk977) D) (E (J 123 (P (P (P (P (S (State.search 153295 202752 133 2) chunk978) (E (J 2183 D) D)) D) (E (J 4555 D) D)) D)) (E (J 131 D) D))) (E (J 143 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 146165 193536 173 2) chunk979) D) D) (E (J 1015 D) D)) D) (E (J 1193 D) D)) D) D) (E (J 1651 D) D)) D) D) (E (J 2825 D) D)) (E (J 3763 D) D)) D) D)) (E (J 155 D) D))) D) (E (J 227 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 131905 175104 269 2) chunk980) D) D) (E (J 1697 D) D)) D) D) (E (J 1997 D) D)) D) D) (E (J 2451 D) D)) D) D) D) D) (E (J 4111 D) D)) (E (J 4793 D) D)) D) D) (E (J 9871 D) D)) D) (E (J 37511 D) D))) (E (J 271 D) D))) D) D) (E (P (P (P (P (S (State.search 110515 142992 41 3) chunk982) D) (E (J 295 D) D)) D) D) (E (P (P D D) D) D)))) (E (J 33 (P (P (P (S (State.search 3335 4320 41 3) chunk990) D) (E (J 447 D) (E (J 657 D) D))) D)) (E (J 35 (S (State.search 96715 125424 37 3) chunk992)) (E (J 35 (P D (E (J 957 D) D))) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk993 : (State.search 115 144 29 4).Closed :=
  checkCertificate_sound cert_chunk993 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk994 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 81 D) D)) D)) D) (E (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 89 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) (E (J 113 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) (E (J 105 D) D)) (E (J 109 D) D)) D) (E (J 119 D) D)) D) D) (E (J 145 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) (E (J 107 D) D)) D) (E (J 115 D) D)) D) D) (E (J 131 D) D)) (E (J 137 D) D)) D) (E (J 155 D) D)) D) D) (E (J 201 D) D)) (E (J 225 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk994 : (State.search 124315 159264 53 3).Closed :=
  checkCertificate_sound cert_chunk994 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk995 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 85 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 87 D) D)) D) D) (E (J 95 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 101 D) D)) D) (E (J 109 D) D)) D) D) (E (J 123 D) D)) (E (J 129 D) D)) D) (E (J 143 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) (E (J 107 D) D)) D) (E (J 115 D) D)) D) D) (E (J 131 D) D)) (E (J 139 D) D)) D) (E (J 157 D) D)) D) D) (E (J 203 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk995 : (State.search 113735 145992 59 3).Closed :=
  checkCertificate_sound cert_chunk995 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk996 : Certificate := (P (P (P (P (P (P (S (State.search 113735 145992 59 3) chunk995) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 105 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 123 D) D)) D) D) (E (J 135 D) D)) D) (E (J 149 D) D)) D) D) (E (J 175 D) D)) (E (J 187 D) D)) D) (E (J 223 D) D)) D) D) (E (J 327 D) D)) (E (J 399 D) D)) D) D) D)) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 127 D) D)) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 149 D) D)) D) D) D) (E (J 173 D) D)) D) D) (E (J 201 D) D)) D) (E (J 229 D) D)) D) D) (E (J 299 D) D)) (E (J 337 D) D)) D) (E (J 469 D) D)) D) D) (E (J 1455 D) D)) (E (J 7097 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk996 : (State.search 113735 145992 47 3).Closed :=
  checkCertificate_sound cert_chunk996 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk997 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D D) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 107 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 117 D) D)) (E (J 123 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) (E (J 149 D) D)) D) (E (J 171 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 101 D) D)) D) D) D) (E (J 111 D) D)) D) D) (E (J 123 D) D)) D) (E (J 133 D) D)) D) D) (E (J 153 D) D)) (E (J 163 D) D)) D) (E (J 189 D) D)) D) D) (E (J 261 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk997 : (State.search 108445 139356 59 3).Closed :=
  checkCertificate_sound cert_chunk997 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk998 : Certificate := (P (P (P (P (P (P (S (State.search 108445 139356 59 3) chunk997) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 111 D) D)) D) (E (J 117 D) D)) (E (J 119 D) D)) D) (E (J 125 D) D)) D) D) D) (E (J 141 D) D)) D) D) (E (J 161 D) D)) D) (E (J 177 D) D)) D) D) (E (J 217 D) D)) (E (J 237 D) D)) D) (E (J 295 D) D)) D) D) (E (J 515 D) D)) (E (J 717 D) D)) D) D) D)) D) D) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 141 D) D)) D) (E (J 149 D) D)) (E (J 153 D) D)) D) (E (J 161 D) D)) (E (J 167 D) D)) D) (E (J 179 D) D)) D) D) D) (E (J 213 D) D)) D) D) (E (J 259 D) D)) D) (E (J 307 D) D)) D) D) (E (J 447 D) D)) (E (J 539 D) D)) D) (E (J 975 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk998 : (State.search 108445 139356 47 3).Closed :=
  checkCertificate_sound cert_chunk998 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk999 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (P (P (P (P (P D (E D D)) D) (E (J 75 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 73 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 107 D) D)) D)) D) D) D)) D) D) (E (P (P (S (State.search 124315 159264 53 3) chunk994) D) D) D)) D) (E (P (S (State.search 113735 145992 47 3) chunk996) D) D)) (E (P (P (S (State.search 108445 139356 47 3) chunk998) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 195 D) D)) D) (E (J 209 D) D)) (E (J 217 D) D)) D) (E (J 235 D) D)) (E (J 247 D) D)) D) (E (J 273 D) D)) D) D) D) (E (J 365 D) D)) D) D) (E (J 519 D) D)) D) (E (J 755 D) D)) D) D) (E (J 3353 D) D))) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk999 : (State.search 2645 3318 41 4).Closed :=
  checkCertificate_sound cert_chunk999 _ (by decide +kernel)

end OddValuation17
